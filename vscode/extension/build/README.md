<!-- Modified for Venticorn. -->
# Generated editor files

- esbuild writes the extension bundle and license notices to `extension/`.
- Vite writes the [Assistant](../../assistant/README.md) webview to `assistant/`.
- TypeScript writes isolated test modules to `test/`, which is excluded from the package.

Each production build clears only its own output directory. Git ignores the generated files.
