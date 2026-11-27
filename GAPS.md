# Gaps and caveats

## Mathematical gaps found during the merge

None identified. The merge in [proof.md](proof.md) keeps the arguments from the source notes and does not silently add new mathematical ingredients.

## Deliberate scope limitations

These are limitations of the result or of the machine verification, not hidden mathematical gaps:

1. All constructed witnesses use two-edge cuts. The cyclically 4-edge-connected forms of the sharpness family and pair characterization remain open.
2. The finite matchings, colourings, SAT computations, and DRAT certificates are finite checks. The infinite-chain, arbitrary-girth, and arbitrary-\((R,W)\) conclusions are proved in the written mathematics, not by exhaustive computation.
3. The DRAT checkers validate the emitted proofs of unsatisfiability. They do not formally prove correctness of the translation from the graph problems to CNF.
4. The Lean development is partial. In particular, the six-state finite block table uses one consolidated `native_decide`, whose native trust axiom appears in [lean/AXIOM_AUDIT.txt](lean/AXIOM_AUDIT.txt). Lean does not yet assemble the end-to-end theorem.
5. The prior-art conclusion is a dated negative literature search (2026-11-26), not a logical proof of priority.
