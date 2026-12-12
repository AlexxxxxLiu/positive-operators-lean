import PositiveInvariantSubspace.LJW.InfiniteReach

/-! Finite weighted estimates for the good descendant set. All sums are finite;
    the lemmas apply to variable margins, not only the original constants.
    This is uncompiled source, with no existence conclusion assumed. -/
noncomputable section
open Polynomial
open scoped BigOperators

namespace PositiveInvariantSubspace.LJW

section FiniteMass
variable {ι : Type*} [Fintype ι]

/-- Weighted Markov, written with indicator sums to avoid division by a
    potentially empty good set. -/
theorem weighted_markov (w e : ι → ℝ) (t ε : ℝ)
    (hw : ∀ i, 0 ≤ w i) (he : ∀ i, 0 ≤ e i) (ht : 0 < t)
    (hmean : (∑ i, w i * e i) ≤ t * ε) :
    (∑ i, if t < e i then w i else 0) ≤ ε := by
  classical
  have hterm (i : ι) : t * (if t < e i then w i else 0) ≤ w i * e i := by
    by_cases hi : t < e i
    · simp only [if_pos hi]
      rw [mul_comm t]
      exact mul_le_mul_of_nonneg_left hi.le (hw i)
    · simp only [if_neg hi, mul_zero]
      exact mul_nonneg (hw i) (he i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [← Finset.mul_sum] at hsum
  exact le_of_mul_le_mul_left (hsum.trans hmean) ht

/-- The complement of two exceptional sets has weight at least 3/4
    when each exceptional set has weight at most 1/8. -/
theorem good_mass_of_two_errors (w e₁ e₂ : ι → ℝ) (t₁ t₂ : ℝ)
    (hw : ∀ i, 0 ≤ w i) (htot : (∑ i, w i) = 1)
    (he₁ : ∀ i, 0 ≤ e₁ i) (he₂ : ∀ i, 0 ≤ e₂ i)
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hm₁ : (∑ i, w i * e₁ i) ≤ t₁ * (1 / 8))
    (hm₂ : (∑ i, w i * e₂ i) ≤ t₂ * (1 / 8)) :
    (3 / 4 : ℝ) ≤ ∑ i, if e₁ i ≤ t₁ ∧ e₂ i ≤ t₂ then w i else 0 := by
  classical
  have b₁ := weighted_markov w e₁ t₁ (1 / 8) hw he₁ ht₁ hm₁
  have b₂ := weighted_markov w e₂ t₂ (1 / 8) hw he₂ ht₂ hm₂
  have hterm (i : ι) : w i ≤
      (if e₁ i ≤ t₁ ∧ e₂ i ≤ t₂ then w i else 0) +
      (if t₁ < e₁ i then w i else 0) + (if t₂ < e₂ i then w i else 0) := by
    by_cases h₁ : e₁ i ≤ t₁
    · have h₁' : ¬ t₁ < e₁ i := not_lt.mpr h₁
      by_cases h₂ : e₂ i ≤ t₂
      · have h₂' : ¬ t₂ < e₂ i := not_lt.mpr h₂
        simp [h₁, h₂, h₁', h₂']
      · have h₂' : t₂ < e₂ i := lt_of_not_ge h₂
        simp [h₁, h₂, h₁', h₂']
    · have h₁' : t₁ < e₁ i := lt_of_not_ge h₁
      by_cases h₂ : e₂ i ≤ t₂
      · have h₂' : ¬ t₂ < e₂ i := not_lt.mpr h₂
        simp [h₁, h₂, h₁', h₂']
      · have h₂' : t₂ < e₂ i := lt_of_not_ge h₂
        simp only [h₁, h₂, h₁', h₂', false_and, if_false, if_true, zero_add]
        linarith [hw i]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  simp only [Finset.sum_add_distrib, htot] at hsum
  linarith

/-- A uniformly positive pairing on a set of positive mass yields a fixed
    positive pairing for the disjoint block sum. Bad blocks may be zero. -/
theorem weighted_pairing_lower (w z : ι → ℝ) (good : ι → Prop)
    [DecidablePred good] (μ ρ : ℝ) (hw : ∀ i, 0 ≤ w i) (hμ : 0 ≤ μ)
    (hmass : ρ ≤ ∑ i, if good i then w i else 0)
    (hgood : ∀ i, good i → μ ≤ z i)
    (hbad : ∀ i, ¬ good i → 0 ≤ z i) :
    μ * ρ ≤ ∑ i, w i * z i := by
  calc
    _ ≤ μ * (∑ i, if good i then w i else 0) :=
      mul_le_mul_of_nonneg_left hmass hμ
    _ = ∑ i, μ * (if good i then w i else 0) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : good i
      · simp only [if_pos hi]
        rw [mul_comm μ]
        exact mul_le_mul_of_nonneg_left (hgood i hi) (hw i)
      · simp only [if_neg hi, mul_zero]
        exact mul_nonneg (hw i) (hbad i hi)

/-- Alternative direct-dual argument: a positive mean of the output
    restriction forces a positive fraction of useful blocks, provided the
    large-norm tail is uniformly integrable. This uses only finite sums. -/
theorem truncated_mean_good_mass (w a b : ι → ℝ) (α M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (htot : (∑ i, w i) = 1)
    (hab : ∀ i, a i ≤ b i) (ha : ∀ i, 0 ≤ a i)
    (hα : 0 < α) (hM : 0 < M)
    (hmean : α ≤ ∑ i, w i * a i)
    (htail : (∑ i, if M < b i then w i * b i else 0) ≤ α / 4) :
    α / (2 * M) ≤ ∑ i, if b i ≤ M ∧ α / 4 ≤ a i then w i else 0 := by
  classical
  let G (i : ι) : Prop := b i ≤ M ∧ α / 4 ≤ a i
  have hterm (i : ι) : w i * a i ≤ w i * (α / 4) +
      (if M < b i then w i * b i else 0) + M * (if G i then w i else 0) := by
    by_cases hb : b i ≤ M
    · have hb' : ¬ M < b i := not_lt.mpr hb
      by_cases ha' : α / 4 ≤ a i
      · have hg : G i := ⟨hb, ha'⟩
        simp only [if_neg hb', if_pos hg, add_zero]
        have hle := mul_le_mul_of_nonneg_left ((hab i).trans hb) (hw i)
        have hnon := mul_nonneg (hw i) (by linarith : 0 ≤ α / 4)
        rw [mul_comm M]
        linarith
      · have hg : ¬ G i := fun h => ha' h.2
        simp only [if_neg hb', if_neg hg, add_zero, mul_zero]
        exact mul_le_mul_of_nonneg_left (lt_of_not_ge ha').le (hw i)
    · have hb' : M < b i := lt_of_not_ge hb
      have hg : ¬ G i := fun h => hb h.1
      simp only [if_pos hb', if_neg hg, mul_zero, add_zero]
      have hle := mul_le_mul_of_nonneg_left (hab i) (hw i)
      have hnon := mul_nonneg (hw i) (by linarith : 0 ≤ α / 4)
      linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    htot, one_mul, ← Finset.mul_sum] at hs
  have hg : α / 2 ≤ M * (∑ i, if G i then w i else 0) := by linarith
  apply (div_le_iff₀ (show 0 < 2 * M by positivity)).mpr
  change α ≤ (∑ i, if G i then w i else 0) * (2 * M)
  linarith [show (∑ i, if G i then w i else 0) * (2 * M) =
      2 * (M * (∑ i, if G i then w i else 0)) by ring]

/-- No conjugate-exponent norm or Lp dual representation is needed.
    If a functional's finite coefficients satisfy a support-size bound F,
    Markov bounds the tail by F(1/M). In the Lebesgue application
    F(t)=t^(1/p) for finite p, from a phase-matched indicator test. -/
theorem tail_of_support_bound (w b : ι → ℝ) (F : ℝ → ℝ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i) (hM : 0 < M)
    (hmean : (∑ i, w i * b i) ≤ 1)
    (hmono : Monotone F)
    (hsub : ∀ J : Finset ι,
      (∑ i ∈ J, w i * b i) ≤ F (∑ i ∈ J, w i)) :
    (∑ i, if M < b i then w i * b i else 0) ≤ F (1 / M) := by
  classical
  have hbudget : (∑ i, w i * b i) ≤ M * (1 / M) := by
    have he : M * (1 / M) = 1 := by field_simp [hM.ne']
    rwa [he]
  have hmass := weighted_markov w b M (1 / M) hw hb hM hbudget
  let J := Finset.univ.filter (fun i => M < b i)
  have hJ : (∑ i ∈ J, w i) ≤ 1 / M := by
    simpa [J, Finset.sum_filter] using hmass
  have hval := (hsub J).trans (hmono hJ)
  simpa [J, Finset.sum_filter] using hval

/-- Direct support-control version of the output-good-mass estimate. -/
theorem good_mass_of_support_bound (w a b : ι → ℝ) (F : ℝ → ℝ) (α M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (htot : (∑ i, w i) = 1)
    (hab : ∀ i, a i ≤ b i) (ha : ∀ i, 0 ≤ a i)
    (hα : 0 < α) (hM : 0 < M)
    (hmean : α ≤ ∑ i, w i * a i) (hbmean : (∑ i, w i * b i) ≤ 1)
    (hmono : Monotone F)
    (hsub : ∀ J : Finset ι,
      (∑ i ∈ J, w i * b i) ≤ F (∑ i ∈ J, w i))
    (hcut : F (1 / M) ≤ α / 4) :
    α / (2 * M) ≤ ∑ i, if b i ≤ M ∧ α / 4 ≤ a i then w i else 0 := by
  have htail := tail_of_support_bound w b F M hw
    (fun i => (ha i).trans (hab i)) hM hbmean hmono hsub
  exact truncated_mean_good_mass w a b α M hw htot hab ha hα hM hmean
    (htail.trans hcut)

/-- Intersection with a second good set loses at most its bad mass. -/
theorem intersect_good_mass (w : ι → ℝ) (G H : ι → Prop)
    [DecidablePred G] [DecidablePred H] (ρ ε : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hG : ρ ≤ ∑ i, if G i then w i else 0)
    (hH : (∑ i, if H i then 0 else w i) ≤ ε) :
    ρ - ε ≤ ∑ i, if G i ∧ H i then w i else 0 := by
  classical
  have hterm (i : ι) : (if G i then w i else 0) ≤
      (if G i ∧ H i then w i else 0) + (if H i then 0 else w i) := by
    by_cases hg : G i <;> by_cases hh : H i <;>
      simp [hg, hh, hw i]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_add_distrib] at hs
  linarith

end FiniteMass

section BlockToWindow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "End" => E →L[ℂ] E

/-- Assemble a fixed-stage window from explicit finite disjoint-block data.
    The pairing identity and split/polynomial estimates are still hypotheses
    to be supplied by the weighted tower, not an assumed cyclicity result. -/
theorem fixed_reach_window_of_weighted_blocks (A : End) (P : ℕ → End)
    (γ : ℕ → ℝ) (x : E) (φ : E →L[ℂ] ℂ) (n : ℕ) (μ ρ : ℝ)
    (hμ : 0 < μ) (hρ : 0 < ρ)
    (hdata : ∀ l : ℕ, n ≤ l →
      ∃ (q : ℂ[X]) (B D : End) (d : ℕ) (w z : Fin d → ℝ)
        (G : Finset (Fin d)),
        ‖B‖ ≤ 1 ∧ ‖D - B‖ ≤ μ * ρ / 4 ∧ ‖B - aeval A q‖ ≤ γ l ∧
        (∀ i, 0 ≤ w i) ∧ (ρ ≤ ∑ i, if i ∈ G then w i else 0) ∧
        (∀ i ∈ G, μ ≤ z i) ∧ (∀ i ∉ G, 0 ≤ z i) ∧
        (φ (D (P l x))).re = ∑ i, w i * z i) :
    FixedReachWindow A P γ x φ := by
  classical
  refine ⟨n, μ * ρ, mul_pos hμ hρ, ?_⟩
  intro l hl
  obtain ⟨q, B, D, d, w, z, G, hB, hsplit, heval, hw, hmass, hgood, hbad, hpair⟩ :=
    hdata l hl
  refine ⟨q, B, D, hB, ?_, hsplit, heval⟩
  rw [hpair]
  exact weighted_pairing_lower w z (fun i => i ∈ G) μ ρ hw hμ.le hmass hgood hbad

end BlockToWindow

end PositiveInvariantSubspace.LJW
