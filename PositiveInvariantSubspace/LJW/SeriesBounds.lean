import PositiveInvariantSubspace.Basic
import Mathlib

/-! Quantitative, exponent-independent lemmas for run09.
This is a new source draft, not a claim of an executed Lean build.
The infinite transitivity assertion is intentionally not assumed here. -/
noncomputable section
open scoped BigOperators Topology
open Filter

namespace PositiveInvariantSubspace.LJW

section OperatorEstimates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "End" => E →L[ℂ] E

/-- Every power of a contraction is a contraction (including the zero power). -/
theorem contraction_power_bound (T : End) (hT : ‖T‖ ≤ 1) (n : ℕ) :
    ‖T ^ n‖ ≤ 1 := by
  induction n with
  | zero =>
    simpa only [pow_zero, ContinuousLinearMap.one_def] using
      (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := E))
  | succ n ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans
      (by nlinarith [mul_le_mul ih hT (norm_nonneg T) zero_le_one])

/-- The old Hilbert-space telescoping lemma only needs a normed space.
    In particular, it applies at p = 1 as well as at p = 2. -/
theorem contraction_power_difference (T U : End)
    (hT : ‖T‖ ≤ 1) (hU : ‖U‖ ≤ 1) (n : ℕ) :
    ‖T ^ n - U ^ n‖ ≤ (n : ℝ) * ‖T - U‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : T ^ (n + 1) - U ^ (n + 1) =
        (T ^ n - U ^ n) * T + U ^ n * (T - U) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub]
      abel
    rw [he]
    calc
      _ ≤ ‖(T ^ n - U ^ n) * T‖ + ‖U ^ n * (T - U)‖ := norm_add_le _ _
      _ ≤ ‖T ^ n - U ^ n‖ * ‖T‖ + ‖U ^ n‖ * ‖T - U‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖T ^ n - U ^ n‖ * 1 + 1 * ‖T - U‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hT (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (contraction_power_bound U hU n) (norm_nonneg _))
      _ ≤ ((n + 1 : ℕ) : ℝ) * ‖T - U‖ := by push_cast; linarith

/-- A nearby nilpotent controls every later power, not just its own nilpotence index. -/
theorem near_nilpotent_power_bound (T U : End)
    (hT : ‖T‖ ≤ 1) (hU : ‖U‖ ≤ 1) {d j : ℕ}
    (hNil : U ^ d = 0) (hdj : d ≤ j) :
    ‖T ^ j‖ ≤ (d : ℝ) * ‖T - U‖ := by
  have hfirst := contraction_power_difference T U hT hU d
  rw [hNil, sub_zero] at hfirst
  calc
    ‖T ^ j‖ = ‖T ^ d * T ^ (j - d)‖ := by
      rw [← pow_add, Nat.add_sub_of_le hdj]
    _ ≤ ‖T ^ d‖ * ‖T ^ (j - d)‖ := norm_mul_le _ _
    _ ≤ ‖T ^ d‖ * 1 :=
      mul_le_mul_of_nonneg_left (contraction_power_bound T hT _) (norm_nonneg _)
    _ ≤ (d : ℝ) * ‖T - U‖ := by simpa only [mul_one] using hfirst

/-- The weighted block estimate in run09 (3.2), before selecting tolerances. -/
theorem weighted_block_bound (T U : End) (hT : ‖T‖ ≤ 1) (hU : ‖U‖ ≤ 1)
    (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) (d D : ℕ) (hNil : U ^ d = 0) :
    (∑ j ∈ Finset.Ico d D, B j * ‖T ^ j‖) ≤
      ((d : ℝ) * ‖T - U‖) * (∑ j ∈ Finset.Ico d D, B j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hdj : d ≤ j := (Finset.mem_Ico.mp hj).1
  calc
    B j * ‖T ^ j‖ ≤ B j * ((d : ℝ) * ‖T - U‖) :=
      mul_le_mul_of_nonneg_left
        (near_nilpotent_power_bound T U hT hU hNil hdj) (hB j)
    _ = _ := mul_comm _ _

/-- Truncated series: the finite part of the run09 perturbation bound. -/
theorem finite_series_difference (T U : End) (hT : ‖T‖ ≤ 1) (hU : ‖U‖ ≤ 1)
    (a : ℕ → ℂ) (d : ℕ) :
    ‖(∑ j ∈ Finset.range d, a j • T ^ j) -
      (∑ j ∈ Finset.range d, a j • U ^ j)‖ ≤
      ‖T - U‖ * (∑ j ∈ Finset.range d, ‖a j‖ * (j : ℝ)) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range d, ‖a j • T ^ j - a j • U ^ j‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      rw [← smul_sub, norm_smul]
      calc
        _ ≤ ‖a j‖ * ((j : ℝ) * ‖T - U‖) :=
          mul_le_mul_of_nonneg_left (contraction_power_difference T U hT hU j) (norm_nonneg _)
        _ = _ := by ring

/-- A single coefficient term is bounded by a prescribed majorant.
Index n here denotes the coefficient of z^(n+1), so the constant term is excluded. -/
theorem dominated_term_bound (T : End) (B : ℕ → ℝ) (a : ℕ → ℂ) (C : ℝ)
    (h : ∀ n, ‖a n‖ ≤ C * B n) (n : ℕ) :
    ‖a n • T ^ (n + 1)‖ ≤ C * (B n * ‖T ^ (n + 1)‖) := by
  rw [norm_smul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h n) (norm_nonneg _)

/-- Absolute convergence in operator norm follows from summability of the weighted
power norms. No scalar radius of convergence, analyticity or transitivity hypothesis. -/
theorem dominated_series_summable [CompleteSpace E] (T : End)
    (B : ℕ → ℝ) (a : ℕ → ℂ) (C : ℝ)
    (hB : Summable (fun n => B n * ‖T ^ (n + 1)‖))
    (h : ∀ n, ‖a n‖ ≤ C * B n) :
    Summable (fun n => a n • T ^ (n + 1)) := by
  have hg : Summable (fun n => C * (B n * ‖T ^ (n + 1)‖)) := hB.mul_left C
  exact Summable.of_norm_bounded hg (dominated_term_bound T B a C h)

end OperatorEstimates
end PositiveInvariantSubspace.LJW
