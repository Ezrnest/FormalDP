# FormalDP proof explorer

Build a local site from the compiled Lean library and the [theorem map](../../notes/theorem-map.md). From a Git checkout with the project dependencies installed, run the following command at the repository root.

```sh
python3 scripts/build_proof_graph.py --serve
```

Open <http://127.0.0.1:8765>. The server only listens on the local machine. Use `--port 8766` to choose another port or omit `--serve` to build an offline copy. Open `.lake/proof-graph/index.html` directly or move the entire generated directory together. Rebuild after changing the Lean sources, theorem map or viewer.

## Find a result

- **Overview** groups imports by mathematical topic. A cycle here can reflect imports between different files belonging to the same pair of topics.
- **Modules** shows file imports. Select a module to list its declarations and open its source.
- **Theorems** displays Lean statements, definitions and proof dependencies. Try searching for `unifiedLocal_minimax_tendsto`.
- **Papers** connects ledger entries to the declarations and modules they mention. Try `thm:all-regime-efficiency`. Ledger text and status labels retain their original language. A *Cross-reference* links a paper label to the library when that row has no separate status.

Use **Scope** to see zCDP efficiency, central (ε, δ)-DP efficiency, van Trees bounds or finite-sample results. Finite-sample results are a code topic only. Shared libraries remain visible in every scope, including the general `FormalDP.Statistics.VanTrees` results. Choose **All topics** to see connections across scopes.

Click a node for details or double-click to focus. **Direction** and **Depth** control how far the explorer follows dependencies or users of the selected node. The display starts with a limit of 180 nodes and warns when it omits nodes. **Nodes → All** removes the limit. Graphs above 500 nodes use a grid layout. **Copy link** saves the current selection and filters. When opened offline, it copies a relative link such as `index.html#view=module` to keep local directory names private. Open it relative to the same exported site.

## Interpret the edges

Arrows run from a dependency to its user. The [Lean exporter](../../scripts/ExportProofGraph.lean) reads constants referenced by compiled declaration types and bodies, including opaque proofs. A blue edge denotes a type reference, even if the body also mentions that constant. A dashed edge in the theorem view collapses a path through hidden declarations. Enable **Generated** to see compiler helpers, constructors and recursors. **External** includes direct references beyond this library.

The overview counts implementation modules with named declarations. Its theorem count includes proposition-valued structure projections and other named theorems in the compiled environment. The separate axiom audit counts the public theorems and lemmas declared in source files.

Paper entries link to backtick-delimited names in the ledger only when they can be resolved unambiguously. Select a dashed paper edge to inspect a path between the named theorems. A module mention alone creates no edge. Each entry can reference multiple declarations, and missing edges do not establish mathematical independence. The graph provides navigation through compiled references. Check the paper and the corresponding Lean statement for the precise hypotheses and scope.

## Maintain the snapshot

The generator records the source fingerprint, Lean version and Mathlib revision. It stops if the Lean sources or ledger change during extraction. The output includes Lean source pages and only the rows of the ledger used for public paper entries. Update `PAPER_SECTIONS` in [the generator](../../scripts/build_proof_graph.py) when a public section heading changes. Inspect the exported text before distributing a snapshot.

```sh
python3 scripts/build_proof_graph.py
python3 scripts/test_proof_graph.py
node --check tools/proof-graph/app.js
```

These tests check declaration coverage, references, source locations, scope filters, exported ledger rows and paper paths. Use `python3 scripts/check_formalization.py --lean-only` for the separate build and axiom audit.

## Third-party assets

The offline viewer loads local files only. The vendored packages came from the npm mirror at jsDelivr.

| Package | Version | Purpose | License |
|---|---|---|---|
| Cytoscape.js | 3.30.4 | Interactive graphs | [MIT](vendor/cytoscape.LICENSE) |
| dagre | 0.8.5 | Layered graph layout | [MIT](vendor/dagre.LICENSE) |
| cytoscape-dagre | 2.5.0 | Layout adapter | [MIT](vendor/cytoscape-dagre.LICENSE) |
