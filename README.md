# Noncongruence of the Nielsen components of PSL₂ over finite fields

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25146443.svg)](https://doi.org/10.5281/zenodo.25146443)

For every finite field F with at least four elements, every generating pair of PSL₂(F), and every positive modulus D, some positive Nielsen word has homology matrix I modulo D but moves the pair up to simultaneous inner conjugacy.

* [One-page interface](CROSSWALK.md): translation to Chen's unnumbered question, Annals of Mathematics 199 (2024), p. 422. Includes the small exceptions q=2,3.
* [Preprint](paper/nielsen.pdf), [LaTeX source](paper/nielsen.tex), [proof outline](paper/PROOF.md), and [review checklist](AUDIT.md).
* [Main Lean theorem](lean/Conclusion.lean): `Chen.psl_noncongruence`. The algebraic theorem is kernel-checked; the standard geometric interpretation of components is cited, not re-formalized.
* [Exact comparison](verification/check.py): finite fields, projective matrices, inner orbits, signed trace dynamics, and published small-case tables.

**Problem source:** [Annals of Mathematics 199 (2024) · Chen, §5.6, p. 422](https://static1.squarespace.com/static/60d92f4398f4bb6a7b5a99c6/t/65dcfcb3b69a510efa7037dd/1708981427968/Chen%2B-%2BNonabelian%2Blevel%2Bstructures%2C%2BNielsen%2Bequivalence%2C%2Band%2BMarkoff%2Btriples.pdf#page=122). [Independent review](REVIEW.md).

## Reproduce

Lean 4.33.1 with Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`), Python 3.10+ without third-party packages. Run from this directory with Elan and Lake installed:

```sh
lake update
lake exe cache get
lake env sh verification/kernel.sh
python3 verification/check.py > check.local.json
cmp verification/check.json check.local.json
```

The shell script builds all twelve project modules from source in a new temporary directory, checks the output and audits the reported axioms. It can also be run with the same toolchain and Mathlib libraries already on LEAN_PATH. [Recorded kernel output](verification/kernel.log): 19 standard-only axiom reports, no warnings. [Reference JSON](verification/check.json): all 23 prime powers up to 49 for signed traces and all 854,820 ordered projective pairs across q≤11, of which 650,130 generate. The finite checks are independent evidence, not a substitute for the uniform proof.

This package is for independent mathematical review; no claim of peer review or priority is made.
