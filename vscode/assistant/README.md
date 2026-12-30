<!-- Modified for Venticorn. -->
# VentiCorn Assistant

This Svelte webview displays proof search results in the [VS Code extension](../extension/README.md).
From the repository root, run

```sh
npm --prefix vscode/assistant ci
npm --prefix vscode/assistant run check
npm --prefix vscode/assistant test
npm --prefix vscode/assistant run build
```

Vite writes the webview to `vscode/extension/build/assistant`.
Use [Launch Extension Host](../../README.md#run-the-vs-code-extension-from-source)
to test it with live proof results.
