# Explicit small witnesses

This directory contains explicit witnesses for the first three upper-boundary cases:

| file stem | construction | vertices | exact \((r,\omega',\omega)\) |
|---|---|---:|---:|
| `R2_petersen` | Petersen graph | 10 | \((2,2,2)\) |
| `R3_chain1` | one 28-vertex block \(H\) | 28 | \((3,4,4)\) |
| `R4_chain2` | chain of two blocks \(H\) | 56 | \((4,6,6)\) |

For each stem there is:

- a headerless graph6 file (`*.g6`), written in numeric vertex order; and
- an edge list (`*.edges`), one unordered edge `u v` per line.

`witnesses.json` records the same metadata in machine-readable form.

## Independent exact check

Run:

```sh
cd witness
uv run --python 3.14 --with 'python-sat==1.9.dev25' python check_witnesses.py
```

The checker is independent of the construction scripts. It parses graph6 itself, cross-checks the edge list, verifies simplicity/cubicity/connectivity/bridgelessness directly, and then uses fresh SAT encodings to compute exact resistance, exact weak oddness, and exact ordinary oddness. It does not merely verify upper witnesses: unsatisfiability at every smaller bound establishes exactness.

Expected final line:

```text
ALL WITNESSES EXACTLY VERIFIED
```

This check is also the final step of `../check/run_all.sh`.
