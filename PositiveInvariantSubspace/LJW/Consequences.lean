import PositiveInvariantSubspace.LJW.Targets

/-! Logical bridges between the precise statements. These do not assert the
    existence of a common positive pair. -/
noncomputable section
open MeasureTheory Polynomial
open scoped ENNReal Topology

namespace PositiveInvariantSubspace.LJW

/-- Ordinary transitivity is exactly the old ordinary closed linear invariant
    subspace criterion, with no restriction to closed ideals or bands. -/
theorem transitiveAt_iff_closed_invariants (p : Exponent) (T : Op ℂ (L p)) :
    TransitiveAt p T ↔
      ∀ M : Submodule ℂ (L p), ClosedInvariant T M → M = ⊥ ∨ M = ⊤ := by
  exact cyclic_iff_trivial_invariants T

/-- The formal series with a single coefficient 1 at degree k+1. -/
def monomialCoeffs (k : ℕ) (n : ℕ) : ℂ := if n = k then 1 else 0

theorem monomialCoeffs_ne_zero (k : ℕ) : monomialCoeffs k ≠ 0 := by
  intro h
  have hk := congrFun h k
  simpa [monomialCoeffs] using hk

theorem monomialCoeffs_dominated (B : ℕ → ℝ) (hB : ∀ n, 1 ≤ B n) (k : ℕ) :
    Dominated B (monomialCoeffs k) := by
  refine ⟨1, zero_le_one, ?_⟩
  intro n
  by_cases hn : n = k
  · simpa [monomialCoeffs, hn] using hB n
  · have hBn : 0 ≤ B n := zero_le_one.trans (hB n)
    simpa [monomialCoeffs, hn] using hBn

theorem evalSeries_monomial (p : Exponent) (T : Op ℂ (L p)) (k : ℕ) :
    EvalSeries p T (monomialCoeffs k) = T ^ (k + 1) := by
  classical
  unfold EvalSeries monomialCoeffs
  rw [tsum_eq_single k]
  · simp
  · intro n hn
    simp [hn]

/-- Run09's target implies the N=1 instance of run06.  This is an implication
    between targets, NOT a proof of either existence assertion. -/
theorem formal_target_implies_all_powers (h : CommonFormalSeriesTarget) :
    CommonAllPowersTarget := by
  obtain ⟨F, _, _, _, _, hF⟩ := h (fun _ => 1) (fun _ => le_rfl)
  have hpow (k : ℕ) :
      (∀ p : Exponent, p.val ≠ ⊤ →
        TransitiveAt p (F.T p ^ (k + 1)) ∧ TransitiveAt p (F.S p ^ (k + 1))) ∧
      WeakStarTransitive (F.T infExp ^ (k + 1)) ∧
      WeakStarTransitive (F.S infExp ^ (k + 1)) := by
    obtain ⟨_, _, _, hfin, hinfT, hinfS⟩ := hF (monomialCoeffs k)
      (monomialCoeffs_ne_zero k) (monomialCoeffs_dominated (fun _ => 1) (fun _ => le_rfl) k)
    simpa only [evalSeries_monomial] using And.intro hfin (And.intro hinfT hinfS)
  refine ⟨F, ?_, ?_⟩
  · intro p hp k hk
    cases k with
    | zero => omega
    | succ n => exact (hpow n).1 p hp
  · intro k hk
    cases k with
    | zero => omega
    | succ n => exact (hpow n).2

end PositiveInvariantSubspace.LJW
