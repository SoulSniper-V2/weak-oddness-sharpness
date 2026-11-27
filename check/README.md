# Python verification bundle

Run everything from this directory:

```sh
cd check
./run_all.sh
```

`run_all.sh` requires `uv` and Python 3.14. It uses ephemeral `uv` environments with the exact tested dependency versions:

- `networkx==3.7`
- `python-sat==1.9.dev25`
- `dratify==0.1.11`

No packages need to be installed into the system Python. In particular, do not use the macOS system Python 3.9 directly. The verifier scripts otherwise use only the Python standard library plus the dependencies above.

The output of the preparation run is saved in [run_all.out](run_all.out).

## Contents

- `verify_sharpness.py` — replays the explicit block matchings and colourings, enumerates all 48 perfect matchings of the block, composes sample chains of lengths 1 through 8, and checks a 616-vertex girth-six expansion.
- `construct_fms.py` — constructs the punctured Petersen graph and the 28-vertex Fiol–Mazzuoccolo–Steffen block.
- `check_realizability.py` — exact SAT computations for small rings, upper-endpoint examples, and joins in both orientations.
- `weak_sat.py` — weak-oddness CNF encoder used by `check_realizability.py`.
- `verify_family.py` — independent finite block-table checker: direct upper witnesses, compressed DRAT lower certificates with `dratify`, interface arithmetic, and period-two colouring templates. Its final legacy printout derives equality from Allie's Theorem 1; the machine-verified content is the displayed pair of inequalities. The written proof in `../proof.md` proves the chain equalities directly and does not need that shortcut.
- `periodic_color_template.json`, `periodic_color_template_even.json` — period-two resistance colouring templates used by `verify_family.py`.
- `artifacts/family/H28.g6` — the 28-vertex block in graph6 format.
- `artifacts/family/family_block_certificates.json` — metadata and explicit witnesses for the six finite block boundary states.
- `artifacts/family/end_s*.cnf.xz`, `end_s*.drat.xz`, `mid_*.cnf.xz`, `mid_*.drat.xz` — compressed CNF and DRAT files for the finite lower-bound certificates.

The independent exact checker for the small publishable witnesses is one directory up at `../witness/check_witnesses.py`; `run_all.sh` invokes it as its final step.

## Optional Lean check

The Python bundle does not build Lean. With Lean 4.36.0 installed separately, run:

```sh
cd ../lean
lake build
lake env lean -j 1 AxiomAudit.lean
```

Read `../lean/VERIFICATION.md` before interpreting that output: the development is partial, and the six-state finite block table uses one consolidated `native_decide` trust step.
