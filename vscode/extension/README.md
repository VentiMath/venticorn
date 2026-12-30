<!-- Modified for Venticorn. -->
# VentiCorn for VS Code

Write Acorn mathematics in `.ac` files, verify theorems on save, and explore proofs in the Assistant.

## Run from source

Follow the [build instructions](https://github.com/VentiMath/venticorn#run-the-vs-code-extension-from-source).
Press **F5** with **Launch Extension Host** selected to build and start a local server.

## Try a first proof

In the new window, run **Venticorn: New Venticorn File** and save this theorem as `hello.ac`.

```acorn
theorem identity(value: Bool) { value = value }
```

A check mark appears beside the theorem once every goal is verified.
Editing clears the result until you save again. Place the cursor on a proposition
to inspect its proof or insert generated proof code.

The Assistant opens beside the first Acorn file. Reopen it with **Venticorn: Show Assistant**
or **Ctrl+Enter** (**Cmd+Enter** on macOS). Type a dot after a name to see completions.

## Libraries and server setup

The editor uses the original library engine. It looks for a library in
`VENTICORN_LIBRARY`, then near the workspace, then in the bundled library.
Use the [command line](https://github.com/VentiMath/venticorn#choose-a-library-and-use-the-cli)
for format 27 projects.

For a local VSIX, set `SERVER_PATH` to the absolute path of the built `venticorn`
executable before starting VS Code. Without it, the extension checks its cache,
then requests a matching server from [VentiMath releases](https://github.com/VentiMath/venticorn/releases).
Use the local build until a matching asset is available.

If startup fails, check **Venticorn Extension** and **Venticorn Language Server**
in the Output panel. Correct the configuration and reload the window.
