# Weak oddness is asymptotically sharp against resistance in snarks

**Result.** For every integer \(R\ge2\) and every girth bound \(g\), there is a finite simple connected snark of girth at least \(g\) with resistance \(r=R\) and weak oddness and oddness \(\omega'=\omega=2R-2\); hence \(\omega'/r=2-2/R\to2\), so the answer to Problem 1 of Imran Allie's `arXiv:2611.32276v1`—“Is the bound \(\omega'(G)<2r(G)\) asymptotically sharp?”—is **yes**. More generally, for every fixed girth bound \(g\), a pair \((R,W)\) occurs as \((r(G),\omega'(G))\) among snarks of girth at least \(g\) exactly when \(R\ge2\), \(W\) is even, and \(R\le W\le2R-2\); every such pair has a witness with \(\omega(G)=W\).

## Convention and scope

This bundle uses Allie's convention (TeX line 99 of `arXiv:2611.32276v1`): snarks are uncolourable bridgeless cubic graphs, **without** connectivity or girth requirements. The constructed graphs are in fact simple and connected. They use two-edge cuts. The cyclically 4-edge-connected (“nontrivial snark”) forms of both the sharpness family and the full pair characterization remain open.

The main written proof is in [proof.md](proof.md). Small explicit witnesses and exact SAT checkers are in [witness/](witness/). Python certificate replay scripts are in [check/](check/). The partial Lean formalization is in [lean/](lean/).

## Credits and prior-art boundaries

The full fixed-girth characterization, the general upper-boundary family \(W=2R-2\), systematic interior synthesis, and uniform witnesses with \(\omega=\omega'=W\) are the contributions presented here. They build on and must be read together with the following published work:

- **M. A. Fiol, G. Mazzuoccolo, and E. Steffen (2018),** *Measures of edge-uncolorability of cubic graphs*, doi:10.37236/6848: the 28-vertex block and two-copy construction; Theorem 23 gives \(r=3\Rightarrow\omega'=4\), and Theorem 24 published the exact values \((r,\omega',\omega)=(4,6,6)\).
- **R. Lukoťka and J. Mazák (2018),** *Weak oddness as an approximation of oddness and resistance in cubic graphs*, doi:10.1016/j.dam.2018.02.021: the basic inequality \(r\le\omega'\le\omega\), and an exact triple \((r,\omega',\omega)=(12,14,16)\).
- **E. Steffen (1998),** *Classifications and characterizations of snarks*, doi:10.1016/S0012-365X(97)00255-0: the low-end fact that resistance at most two forces equality of resistance and oddness, used in the \(R=2\) boundary.
- **J. Karabáš, E. Máčajová, R. Nedela, and M. Škoviera (2022),** *Girth, oddness, and colouring defect of snarks*, doi:10.1016/j.disc.2022.113040: cyclically 5-edge-connected snarks of resistance and oddness two with arbitrarily large girth. Since resistance two forces weak oddness two, these imply \((r,\omega',\omega)=(2,2,2)\); thus the \(R=2,W=2\) arbitrary-girth case is already published.
- **L. Jin and E. Steffen (2017),** *Petersen cores and the oddness of cubic graphs*, doi:10.1002/jgt.22014: families with \(r=\omega=2k\), which force the even diagonal pairs \((R,W)=(2k,2k)\) because \(r\le\omega'\le\omega\).
- **I. Allie, `arXiv:2611.32276v1`:** Theorem 1, \(\omega'(G)<2r(G)\), supplies the upper-bound half of the necessity argument and poses the sharpness problem answered here.
- **I. Allie (2019),** *Oddness to resistance ratios in cubic graphs*, doi:10.1016/j.disc.2018.10.014: resistance-three, weak-oddness-four examples with unbounded ordinary oddness, used only in the supplementary independence result in Section 8 of the proof.
- **I. Allie (2026),** *Resistance, oddness and colouring defect of snarks*, doi:10.1016/j.disc.2025.114804: its prescribed resistance/ordinary-oddness theorem implies the girth-5 lower-boundary pairs \((R,2\lceil R/2\rceil)\) for \(R\ge3\), although not arbitrary-girth control or the full weak-oddness characterization.

A dated literature sweep on 2026-11-26 found no published statement of the full characterization. That sweep is a negative search result, not a proof of priority.

## How to reproduce

The Python check bundle requires only Python 3.14 and [`uv`](https://docs.astral.sh/uv/); dependencies are installed ephemerally by `uv`. Do not use the macOS system Python 3.9.

```sh
cd check
./run_all.sh
```

The script writes its transcript to `check/run_all.out` and otherwise uses `uv`'s normal ephemeral dependency environments/cache. It runs:

1. `verify_sharpness.py` — checks the finite matchings and colourings, independently enumerates all 48 perfect matchings of the 28-vertex block, composes sample chains through length 8, and checks a 616-vertex girth-six expansion.
2. `check_realizability.py` — exact SAT computations for rings, upper-family examples, and 12 oriented join cases listed in the output.
3. `verify_family.py` — direct validation of six finite block witnesses, replay of six compressed DRAT lower-bound certificates with `dratify`, and validation of the period-two colouring templates.
4. `../witness/check_witnesses.py` — an independent graph6/edge-list parser and exact SAT computation of \((r,\omega',\omega)\) for the explicit Petersen, one-block, and two-block witnesses.

The captured output from the run used to prepare this bundle is [check/run_all.out](check/run_all.out).

The small witnesses can be checked separately:

```sh
cd witness
uv run --python 3.14 --with 'python-sat==1.9.dev25' python check_witnesses.py
```

### Optional Lean check

The Lean source uses core Lean 4.36.0 and no Mathlib. With Lean/elan installed:

```sh
cd lean
lake build
lake env lean -j 1 AxiomAudit.lean
```

## Full Lean proof of the answer to Problem 1

`lean-mathlib/` (Lean 4 v4.36.0 with Mathlib) proves the end-to-end statement `AllieSpec.problem1_answer`: for every $R\ge3$ there is a finite connected snark $G$ with resistance $r(G)=R$ and weak oddness = oddness = $2R-2$. Snarks, resistance, even factors, 2-factors, weak oddness and oddness are defined from scratch in `AllieSpec/Spec.lean`, using Mathlib's `SimpleGraph`. `#print axioms AllieSpec.problem1_answer` reports only `[propext, Classical.choice, Quot.sound]`. The proof uses no `sorry` and no `native_decide`. The older `SnarkOddness` library is bundled here because `AllieSpec` imports some of its lemmas, but none of the lemmas it uses depend on `native_decide`.

```sh
cd lean-mathlib
lake exe cache get   # Mathlib build cache
lake build
lake env lean AxiomAudit.lean
```

This covers Theorem A, the chain family. The arbitrary-girth lift and the full (R,W) pair characterization are still checked only on paper and with the scripts.

## What the machine checks do and do not prove

- The Python scripts check finite certificates and exact small cases. They do not by themselves prove the infinite families or the arbitrary-girth construction.
- The DRAT certificates conclusively verify unsatisfiability of the emitted finite CNFs, but the correctness of the translation from graph properties to those CNFs is a mathematical claim checked by the surrounding proof and scripts, not a formal compiler correctness proof.
- The Lean development checks finite block certificates, exact chain-resistance arithmetic, connectivity/component lemmas, factor-assembly certificates, cut and parity lemmas, and punctured-Petersen ring lower bounds. It does not assemble the infinite-chain theorem (see `lean-mathlib/` for that), the arbitrary-girth lift, the abstract join theorem, or the full pair characterization.
- The six-state finite block-cost table in Lean is discharged by one consolidated `native_decide`. The axiom audit records the auto-generated native-compilation trust axiom `SnarkOddness.all_finite_checks._native.native_decide.ax_1_1`; the ring lower bounds and several supporting modules do not use it. See [lean/VERIFICATION.md](lean/VERIFICATION.md) and [lean/AXIOM_AUDIT.txt](lean/AXIOM_AUDIT.txt).

## How this was produced

Arush Wadhawan (Green Hope High School) directed AI research agents: Claude Opus 5.5, together with AI coding agents for the computations and the Lean code. The agents found the construction, wrote the proof and wrote the checking code, and Arush reviewed the argument. No human referee has checked the full proof yet, so corrections are very welcome. A complete Lean 4 formalization of Theorem A (with Mathlib) is in `lean-mathlib/`.

## License

Text and documentation are CC-BY-4.0; code is MIT. See [LICENSE](LICENSE).
