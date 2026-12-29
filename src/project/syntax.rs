// Modified for Venticorn.
//! Source preparation has no access to a project's proof scope.
use crate::elaboration;
use crate::statement::Statement;
use crate::token::{Token, TokenIter, TokenType};

pub(crate) struct ParsedSource {
    pub(crate) paths: Vec<(Token, String)>,
    pub(crate) statements: Vec<Statement>,
    pub(crate) error: Option<elaboration::ElaborationError>,
    pub(crate) axiom: Option<Token>,
    pub(crate) proof_marker: Option<Token>,
}

impl ParsedSource {
    pub(crate) fn parse(tokens: Vec<Token>) -> Self {
        let proof_marker = tokens
            .iter()
            .find(|t| t.token_type == TokenType::By)
            .cloned();
        let axiom = tokens
            .iter()
            .find(|t| t.token_type == TokenType::Axiom)
            .cloned();
        let mut paths = Vec::new();
        // A qualified library reference creates a dependency, never a
        // local alias. Only follow complete paths in the source token stream.
        // Comments, unrelated workspace files and open tabs grant no names.
        for (i, token) in tokens.iter().enumerate() {
            if token.token_type != TokenType::Lib
                || tokens.get(i + 1).map(|t| t.token_type) != Some(TokenType::LeftParen)
            {
                continue;
            }
            let mut cursor = i + 2;
            let mut parts = Vec::new();
            while let Some(t) = tokens
                .get(cursor)
                .filter(|t| t.token_type == TokenType::Identifier)
            {
                parts.push(t.text());
                cursor += 1;
                if tokens.get(cursor).map(|t| t.token_type) != Some(TokenType::Dot) {
                    break;
                }
                cursor += 1;
            }
            if parts.is_empty()
                || tokens.get(cursor).map(|t| t.token_type) != Some(TokenType::RightParen)
                || tokens.get(cursor + 1).map(|t| t.token_type) != Some(TokenType::Dot)
                || tokens.get(cursor + 2).map(|t| t.token_type) != Some(TokenType::Identifier)
            {
                continue;
            }
            let path = parts.join(".");

            if !paths.iter().any(|(_, prior)| prior == &path) {
                paths.push((token.clone(), path));
            }
        }
        // Save the first parse error after the valid prefix. An earlier
        // elaboration error must still be diagnosed first.
        let mut input = TokenIter::new(tokens);
        let mut statements = vec![];
        let error = loop {
            match Statement::parse(&mut input, false) {
                Ok((Some(statement), _)) => statements.push(statement),
                Ok((None, _)) => break None,
                Err(error) => break Some(error),
            }
        };
        Self {
            paths,
            statements,
            error,
            axiom,
            proof_marker,
        }
    }
}

#[test]
fn qualified_paths_keep_first_use_order_and_do_not_grant_visibility() {
    let parsed = ParsedSource::parse(Token::scan(
        "theorem t { lib(z).p and lib(a.b).q and lib(z).p }\n// lib(hidden).r\n",
    ));
    assert_eq!(
        parsed
            .paths
            .iter()
            .map(|(_, p)| p.as_str())
            .collect::<Vec<_>>(),
        ["z", "a.b"]
    );
    assert!(parsed.error.is_none());
}
