# Categorical locality

This repository contains the Lean formalization accompanying the paper *Categorical locality*.
It constructs the symmetric monoidal category of localities, proves that monoidal adjunctions lift to locality categories, and compares set-based and categorical locality vector spaces.
It also formalizes summability of locality morphisms and the enriched ambient category in which locality morphisms are recovered as self-local elements.

## Building

The project uses Lean 4.35.0 and mathlib v4.35.0. With Elan installed, run the following from the repository root:

```sh
lake build
```

Use `import Locality` to load the library.
