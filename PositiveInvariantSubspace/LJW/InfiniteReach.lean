import PositiveInvariantSubspace.LJW.Targets
import Mathlib

/-!
The Banach-space limit part of run06/run09, separated from the finite
weighted Split/Reach construction. This file is a proof-source draft: the
current execution environment has no Lean toolchain.

The limit argument uses actual continuous linear functionals on E, not
Hilbert orthogonality, and does not assume a representation of the Lp dual.
The construction still owes the finite-window hypotheses below. In particular,
this file does not prove existence of a common positive operator.
-/
noncomputable section
open Filter Polynomial
open scoped Topology BigOperators

namespace PositiveInvariantSubspace.LJW

section BanachLimit
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "End" => E →L[ℂ] E
local notation "DualE" => E →L[ℂ] ℂ

/-- Hahn–Banach on the actual closed polynomial-orbit quotient. -/
theorem cyclic_of_dual_polynomial_separation (A : End) (x : E)
    (h : ∀ φ : DualE, φ ≠ 0 → ∃ q : ℂ[X], φ ((aeval A q) x) ≠ 0) :
    Cyclic A x := by
  obtain ⟨M, hM, hleast⟩ := closure_orbit_least A x
  have htop : M = ⊤ := by
    by_contra hnot
    have hy : ∃ y : E, y ∉ M := by
      by_contra! hall
      exact hnot (top_unique (fun y _ => hall y))
    obtain ⟨y, hy⟩ := hy
    letI : IsClosed (M : Set E) := hleast.1.1.1
    let Q : E →L[ℂ] (E ⧸ M) :=
      M.mkQ.mkContinuous 1 (fun z => by
        rw [one_mul]
        exact Submodule.Quotient.norm_mk_le M z)
    have Q_zero (z : E) : Q z = 0 ↔ z ∈ M := by
      change (Submodule.Quotient.mk z : E ⧸ M) = 0 ↔ z ∈ M
      exact Submodule.Quotient.mk_eq_zero M
    have hQy : Q y ≠ 0 := fun h0 => hy ((Q_zero y).mp h0)
    obtain ⟨ψ, hψ⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hQy
    let φ : DualE := ψ.comp Q
    have hφ : φ ≠ 0 := by
      intro he
      apply hψ
      have he' := DFunLike.congr_fun he y
      simpa [φ] using he'
    obtain ⟨q, hq⟩ := h φ hφ
    have hmem : (aeval A q) x ∈ M := by
      change (aeval A q) x ∈ (M : Set E)
      rw [hM]
      exact subset_closure ⟨q, rfl⟩
    have hQ : Q ((aeval A q) x) = 0 := (Q_zero _).mpr hmem
    exact hq (by simp [φ, hQ])
  exact dense_iff_closure_eq.mpr (by rw [← hM, htop]; rfl)

/-- Real-part comparison for arbitrary continuous dual functionals.
    Unlike the original L2 lemma, there is no inner-product hypothesis. -/
theorem dual_operator_difference (D B : End) (x : E) (φ : DualE)
    (hx : ‖x‖ ≤ 1) (hφ : ‖φ‖ ≤ 1) :
    (φ (D x)).re - (φ (B x)).re ≤ ‖D - B‖ := by
  rw [← Complex.sub_re, ← map_sub]
  change (φ ((D - B) x)).re ≤ ‖D - B‖
  calc
    _ ≤ ‖φ ((D - B) x)‖ := Complex.re_le_norm _
    _ ≤ ‖φ‖ * ‖(D - B) x‖ := φ.le_opNorm _
    _ ≤ ‖(D - B) x‖ := mul_le_of_le_one_left (norm_nonneg _) hφ
    _ ≤ ‖D - B‖ := ((D - B).le_opNorm x).trans
      (mul_le_of_le_one_right (norm_nonneg _) hx)

/-- Projection replacement: the functional is never approximated in its
    norm, which is important when the dual of L1 is L∞. -/
theorem dual_input_difference (B P : End) (x : E) (φ : DualE)
    (hB : ‖B‖ ≤ 1) (hφ : ‖φ‖ ≤ 1) :
    (φ (B (P x))).re - (φ (B x)).re ≤ ‖x - P x‖ := by
  rw [← Complex.sub_re, ← map_sub, ← map_sub]
  calc
    _ ≤ ‖φ (B (P x - x))‖ := Complex.re_le_norm _
    _ ≤ ‖φ‖ * ‖B (P x - x)‖ := φ.le_opNorm _
    _ ≤ ‖B (P x - x)‖ := mul_le_of_le_one_left (norm_nonneg _) hφ
    _ ≤ ‖P x - x‖ := (B.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hB)
    _ = ‖x - P x‖ := norm_sub_rev _ _

/-- Exact three-error inequality for one stage: finite block splitting,
    input projection, and polynomial evaluation at the limit. -/
theorem dual_three_error_bound (A B D P : End) (q : ℂ[X])
    (x : E) (φ : DualE) (hx : ‖x‖ ≤ 1) (hφ : ‖φ‖ ≤ 1)
    (hB : ‖B‖ ≤ 1) (hP : ‖P‖ ≤ 1) :
    (φ (D (P x))).re - (‖D - B‖ + ‖x - P x‖ + ‖B - aeval A q‖) ≤
      (φ ((aeval A q) x)).re := by
  have hPx : ‖P x‖ ≤ 1 := (P.le_opNorm x).trans
    ((mul_le_of_le_one_left (norm_nonneg x) hP).trans hx)
  have h₁ := dual_operator_difference D B (P x) φ hPx hφ
  have h₂ := dual_input_difference B P x φ hB hφ
  have h₃ := dual_operator_difference B (aeval A q) x φ hx hφ
  linarith

/-- A fixed positive margin, BEFORE taking the limit. `D` is the lift of
    the disjoint sum at a later stage; `B` is the split polynomial lift.
    The finite estimate must be proved separately for each normalized pair;
    it is not supplied by an existence axiom or interpolation of cyclicity. -/
def FixedReachWindow (A : End) (P : ℕ → End) (γ : ℕ → ℝ)
    (x : E) (φ : DualE) : Prop :=
  ∃ (n : ℕ) (m : ℝ), 0 < m ∧
    ∀ l : ℕ, n ≤ l → ∃ (q : ℂ[X]) (B D : End),
      ‖B‖ ≤ 1 ∧ m ≤ (φ (D (P l x))).re ∧
      ‖D - B‖ ≤ m / 4 ∧ ‖B - aeval A q‖ ≤ γ l

/-- Uniformly late finite estimates produce a genuinely separating polynomial.
    The stage n and margin m are fixed before l is sent to infinity. -/
theorem fixed_reach_window_separates (A : End) (P : ℕ → End) (γ : ℕ → ℝ)
    (x : E) (φ : DualE) (hx : ‖x‖ ≤ 1) (hφ : ‖φ‖ ≤ 1)
    (hP : ∀ l, ‖P l‖ ≤ 1)
    (hPx : Tendsto (fun l => ‖x - P l x‖) atTop (𝓝 0))
    (hγ : Tendsto γ atTop (𝓝 0))
    (hwin : FixedReachWindow A P γ x φ) :
    ∃ q : ℂ[X], 0 < (φ ((aeval A q) x)).re := by
  obtain ⟨n, m, hm, hw⟩ := hwin
  have hsmallP : ∀ᶠ l in atTop, ‖x - P l x‖ < m / 4 :=
    hPx.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < m / 4))
  have hsmallγ : ∀ᶠ l in atTop, γ l < m / 4 :=
    hγ.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < m / 4))
  have hev : ∀ᶠ l in atTop, n ≤ l ∧ ‖x - P l x‖ < m / 4 ∧ γ l < m / 4 :=
    (eventually_ge_atTop n).and (hsmallP.and hsmallγ)
  obtain ⟨l, hl, hp, hg⟩ := hev.exists
  obtain ⟨q, B, D, hB, hD, hsplit, heval⟩ := hw l hl
  have h := dual_three_error_bound A B D (P l) q x φ hx hφ hB (hP l)
  exact ⟨q, by linarith⟩

/-- One abstract theorem for both A=T^k and A=a(T). It proves ordinary
    norm-cyclicity, rather than band irreducibility or only a dense collection
    of cyclic vectors. No reflexivity hypothesis is used. -/
theorem transitive_of_fixed_reach_windows (A : End) (P : ℕ → End) (γ : ℕ → ℝ)
    (hP : ∀ l, ‖P l‖ ≤ 1)
    (hPx : ∀ x : E, Tendsto (fun l => ‖x - P l x‖) atTop (𝓝 0))
    (hγ : Tendsto γ atTop (𝓝 0))
    (hw : ∀ (x : E) (φ : DualE), ‖x‖ = 1 → ‖φ‖ = 1 →
      FixedReachWindow A P γ x φ) : ∀ x : E, x ≠ 0 → Cyclic A x := by
  intro x hx
  apply cyclic_of_dual_polynomial_separation A x
  intro φ hφ
  let c : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ)
  let d : ℂ := ((‖φ‖⁻¹ : ℝ) : ℂ)
  have hcx : ‖c • x‖ = 1 := by simp [c, norm_smul, hx]
  have hdφ : ‖d • φ‖ = 1 := by simp [d, norm_smul, hφ]
  obtain ⟨q, hq⟩ := fixed_reach_window_separates A P γ (c • x) (d • φ)
    hcx.le hdφ.le hP (hPx _) hγ (hw _ _ hcx hdφ)
  refine ⟨q, ?_⟩
  intro hz
  have hzero : (d • φ) ((aeval A q) (c • x)) = 0 := by
    simp [hz]
  rw [hzero] at hq
  simp at hq

end BanachLimit

section LpConsequence
/-- Instantiation at any one of the actual finite-exponent Lebesgue spaces.
    The input hypotheses are windows for every continuous functional, not an
    interpolation conclusion. The caller still owes the tower construction. -/
theorem transitiveAt_of_fixed_reach_windows (p : Exponent) (A : Op ℂ (L p))
    (P : ℕ → Op ℂ (L p)) (γ : ℕ → ℝ)
    (hP : ∀ l, ‖P l‖ ≤ 1)
    (hPx : ∀ x : L p, Tendsto (fun l => ‖x - P l x‖) atTop (𝓝 0))
    (hγ : Tendsto γ atTop (𝓝 0))
    (hw : ∀ (x : L p) (φ : L p →L[ℂ] ℂ), ‖x‖ = 1 → ‖φ‖ = 1 →
      FixedReachWindow A P γ x φ) : TransitiveAt p A :=
  transitive_of_fixed_reach_windows A P γ hP hPx hγ hw
end LpConsequence

end PositiveInvariantSubspace.LJW
