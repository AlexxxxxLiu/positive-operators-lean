# Positive operators on Lebesgue spaces in Lean 4

**LJW · [@AlexxxxxLiu](https://github.com/AlexxxxxLiu)** · [中文说明](README.zh-CN.md) · [Formal statements](PositiveInvariantSubspace/LJW/Targets.lean) · [Audit log](work25_audit.log) · [Sources and acknowledgements](NOTICE.md)

When does taking a power of an operator create a nontrivial closed invariant subspace? Can an infinite series of powers still have every nonzero vector cyclic, even when the corresponding scalar series has radius of convergence zero?

This repository gives two constructions on complex $L^p[0,1]$ with Lebesgue measure. The first lets us **prescribe exactly which powers have a nontrivial closed invariant subspace** by choosing a period. The second lets us **prescribe the growth of the coefficients** before choosing operators that work for every series within that bound.

## 1. A coprimality test for every positive power

[Statement](PositiveInvariantSubspace/LJW/Targets.lean#L96) · [Proof of `common_graded_powers`](PositiveInvariantSubspace/LJW.lean#L15432)

Fix any integer $N\ge 1$. There is a pair of positive operators $T,S$ and a measurable partition of the unit interval into $N$ pieces of positive measure, up to null sets. The operators move supports by one label in opposite directions modulo $N$.

For **every** $1\le p<\infty$, every integer $k\ge 1$, and either $A=T$ or $A=S$, the same pair satisfies

$$
A_p^k \text{ has no nontrivial closed invariant subspace}
\quad\Longleftrightarrow\quad \gcd(k,N)=1.
$$

Set $d=\gcd(k,N)$. Group the labels by their residues modulo $d$. Each of the resulting $d$ sectors is invariant under $A_p^k$. Within each sector, the restricted power has every nonzero vector cyclic. This last assertion goes beyond the fact that the label shift preserves the sectors.

**Example with $N=6$.** Label the pieces from 0 to 5 and keep the operators fixed.

| Power | Sectors | Consequence for finite $p$ |
| --- | --- | --- |
| $k=5$ | All six labels together | Every nonzero vector is cyclic on the whole space. |
| $k=4$ | Even labels and odd labels | The whole space has proper invariant subspaces. On each parity sector every nonzero vector is cyclic. |
| $k=6$ | Six separate labels | The restriction to each of the six pieces has every nonzero vector cyclic. |

The theorem determines when the whole space is transitive and describes these sectors. A classification of all invariant subspaces mixing different sectors would be a further question.

## 2. Formal series with arbitrarily prescribed coefficient growth

[Statement](PositiveInvariantSubspace/LJW/Targets.lean#L130) · [Proof of `common_formal_series`](PositiveInvariantSubspace/LJW.lean#L16604)

First choose **any** real sequence $B_n\ge 1$. There is then a single pair $T,S$ that works simultaneously for **every** nonzero complex sequence $a$ satisfying $|a_n|\le C B_n$ for some finite $C\ge 0$. For $A=T$ and $A=S$, the series

$$
F_a(A_p)=\sum_{n=0}^{\infty} a_n A_p^{n+1}
$$

converges absolutely in operator norm for every $1\le p\le\infty$. Its values agree on intersections of the spaces. For finite $p$, every nonzero vector is cyclic for $F_a(A_p)$. The coefficients may have arbitrary complex phases, so the sum itself need not be positive.

**Example with factorial growth.** Choose $B_n=n!$. The scalar series $\sum_{n\ge0}n!z^{n+1}$ diverges at every $z\ne0$. The corresponding operator series converges absolutely and has the cyclicity property. The same pair works for every other nonzero sequence bounded by a constant times $n!$. In particular, the coefficients of any power series with positive radius of convergence grow at most exponentially and hence are bounded by a constant times $n!$. The example therefore covers all nonzero analytic germs at zero with zero constant term as well.

The endpoint estimate built into the theorem is

$$
\sum_{n=0}^{\infty} B_n \max\bigl(\lVert A_1^{n+1}\rVert,\lVert A_\infty^{n+1}\rVert\bigr)\le \frac14.
$$

Taking just one nonzero coefficient gives a single power. Lean also checks [the implication from the series theorem to simultaneous transitivity of all positive powers](PositiveInvariantSubspace/LJW/Consequences.lean#L46). The two main theorems are separate existence statements. Their pairs may differ.

## What the conclusions mean

- **One compatible pair across exponents.** Both [operator families](PositiveInvariantSubspace/LJW/Targets.lean#L51) preserve nonnegative functions, have norm at most one and spectral radius zero, and agree almost everywhere on intersections within each family. For conjugate exponents $p,q$, the integral pairing satisfies $\langle T_p f,g\rangle=\langle f,S_qg\rangle$.
- **Finite exponents, including $p=1$.** A vector $f$ is cyclic for $U$ if polynomials $P(U)f$ approximate every target in norm. For instance, any closed invariant subspace containing $f$ must contain every such approximation. This explains the [equivalence with the closed invariant subspace criterion](PositiveInvariantSubspace/LJW/Consequences.lean#L13).
- **The endpoint $p=\infty$.** The conclusion uses [weak-star separation](PositiveInvariantSubspace/LJW/Targets.lean#L45). For nonzero $f$ and a nonzero $L^1$ test function $w$, some polynomial $P$ gives $\langle P(U)f,w\rangle\ne 0$. In the sector statement both functions are supported on that sector. No norm-density claim is made at infinity.

The examples illustrate the quantified statements. The [Lean declarations](scripts/check_ljw_release.lean) specify the exact scope of the formal verification.

## Reproduce the checks

Install [elan](https://github.com/leanprover/elan) and Git, then run

```bash
git clone https://github.com/AlexxxxxLiu/positive-operators-lean.git
cd positive-operators-lean
bash scripts/verify_work25.sh
```

The script uses [Lean 4.35.0](lean-toolchain) and the pinned [dependencies](lake-manifest.json). It fetches the Mathlib cache, builds both project targets, checks the exact theorem types and axiom dependencies, and replays declarations in the Lean kernel. Set `WORK25_FETCH_CACHE=0` when the cache is already installed. A plain `lake build` uses the upstream default target. To build the two proofs directly, run `lake build PositiveInvariantSubspace.LJW`.

```lean
import PositiveInvariantSubspace.LJW

open PositiveInvariantSubspace.LJW

#check (common_graded_powers : CommonGradedPowersTarget)
#check (common_formal_series : CommonFormalSeriesTarget)
#print axioms common_graded_powers
#print axioms common_formal_series
```

## Verification recorded on 12 December 2026

| Check | Result |
| --- | --- |
| [Both theorem types and their axioms](logs/check_ljw_release.log) | Each uses only `propext`, `Classical.choice`, and `Quot.sound` |
| [LJW axiom audit](logs/check_ljw_draft_axioms.log) | 2,677 declarations |
| [Base and bipartite axiom audit](logs/check_bipartite_band_axioms.log) | 1,027 declarations |
| [Lean kernel replay](logs/replay_work25.log) | 3,682 declarations across 21 modules, including both theorems |

The axiom checks include 22 compiler-generated `_unsafe_rec` helpers that the kernel replay omits. The [build log](logs/certbuild.log) includes 361 warnings and zero errors. These checks concern the stated Lean propositions. Mathematical review and questions of historical priority are separate.

The verified [aggregate module](PositiveInvariantSubspace/LJW.lean) combines 82 proof files in dependency order. Eight foundational LJW modules remain separate. The [source map](reference/source-map.tsv) locates each original proof file. Draft-status comments in the source predate the successful build. The repository preserves the checked source bytes. [SHA256SUMS](SHA256SUMS) covers the distributed files other than the checksum list itself.
