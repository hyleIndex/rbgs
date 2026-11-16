# Documentation

This directory holds proof write-ups. `ARTIFACT.md` at the
repository root is the guide to the Rocq development of the Relaxed
Linearizability paper, and `memory/`, `interfaces/` and `examples/View/`
have their own README files. The Rocq sources of the build (`_CoqProject`) are
under `models/`, `memory/`, `examples/`, `structures/` and `interfaces/`.

## `proof-details/`

LaTeX write-ups of the finished proofs. The `.tex` sources are tracked; the
`.pdf` files are build products and are ignored by git. Rebuild with:

```sh
cd docs/proof-details && pdflatex <name>.tex
```
