import PositiveInvariantSubspace.BipartiteOrder
import BanLat.Substructures.Band.BandProjection.Basic

/-! The real restriction of the even projection is a nontrivial projection
band. The square of the same constructed positive transitive operator
preserves this band. The general projection characterization used here is
the existing BanLat theorem; only its constructed instance is new. -/

noncomputable section
open scoped Topology ComplexOrder

namespace PositiveInvariantSubspace

theorem realInclusion_injective : Function.Injective realInclusion := by
  intro f g h
  have := congrArg realPart h
  simpa only [realPart_inclusion] using this

theorem positive_ext_real {P Q : Op ℂ H} (hP : LatticePositive P)
    (hQ : LatticePositive Q) (hR : realRestriction P = realRestriction Q) : P = Q := by
  apply ContinuousLinearMap.ext
  intro f
  conv_lhs => rw [parts_decomposition f]
  conv_rhs => rw [parts_decomposition f]
  simp only [map_add, map_smul, (realRestriction_spec hP).1,
    (realRestriction_spec hQ).1, hR]

theorem realRestriction_zero : realRestriction (0 : Op ℂ H) = 0 := by
  apply ContinuousLinearMap.ext
  intro f
  simp [realRestriction]

theorem realRestriction_one : realRestriction (1 : Op ℂ H) = 1 := by
  apply ContinuousLinearMap.ext
  intro f
  exact realPart_inclusion f

theorem evenProjection_idempotent : evenProjection * evenProjection = evenProjection := by
  have hU (x : H) : parityExtension (parityExtension x) = x :=
    DFunLike.congr_fun parityExtension_square x
  apply ContinuousLinearMap.ext
  intro x
  change (2 : ℂ)⁻¹ • ((2 : ℂ)⁻¹ • (x + parityExtension x) +
    parityExtension ((2 : ℂ)⁻¹ • (x + parityExtension x))) =
      (2 : ℂ)⁻¹ • (x + parityExtension x)
  simp only [map_smul, map_add, hU]
  module

theorem evenProjection_nontrivial : evenProjection ≠ 0 ∧ evenProjection ≠ 1 := by
  constructor
  · intro h
    obtain ⟨x, hx, hUx⟩ := parityExtension_both_signs.1
    have hPx : evenProjection x = x := by
      change (2 : ℂ)⁻¹ • (x + parityExtension x) = x
      rw [hUx]
      module
    rw [h] at hPx
    exact hx hPx.symm
  · intro h
    obtain ⟨y, hy, hUy⟩ := parityExtension_both_signs.2
    have hPy : evenProjection y = 0 := by
      change (2 : ℂ)⁻¹ • (y + parityExtension y) = 0
      rw [hUy]
      simp
    rw [h] at hPy
    exact hy hPy

theorem realEven_idempotent :
    realRestriction evenProjection * realRestriction evenProjection =
      realRestriction evenProjection := by
  apply ContinuousLinearMap.ext
  intro f
  apply realInclusion_injective
  change realInclusion (realRestriction evenProjection (realRestriction evenProjection f)) = _
  simp only [← (realRestriction_spec evenProjection_positive).1]
  exact DFunLike.congr_fun evenProjection_idempotent (realInclusion f)

theorem realEven_le_one :
    (realRestriction evenProjection).toLinearMap ≤ LinearMap.id := by
  rw [Positive.le_iff]
  intro f hf
  have hq := (realRestriction_spec oddProjection_positive).2 f hf
  have hsum := DFunLike.congr_fun parity_projections_complementary (realInclusion f)
  have heq := congrArg realPart hsum
  change realPart (evenProjection (realInclusion f) + oddProjection (realInclusion f)) =
    realPart (realInclusion f) at heq
  rw [map_add, realPart_inclusion] at heq
  change realRestriction evenProjection f + realRestriction oddProjection f = f at heq
  exact (le_add_of_nonneg_right hq).trans_eq heq

theorem exists_real_even_band :
    ∃ B : ProjectionBand HR, B.bandProjection = (realRestriction evenProjection).toLinearMap := by
  apply (ProjectionBand.bandProjection_iff _).2
  refine ⟨?_, (Positive.zero_le_iff).2 (realRestriction_spec evenProjection_positive).2,
    realEven_le_one⟩
  exact congrArg ContinuousLinearMap.toLinearMap realEven_idempotent

def realEvenBand : ProjectionBand HR := exists_real_even_band.choose

theorem realEvenBand_projection :
    realEvenBand.bandProjection = (realRestriction evenProjection).toLinearMap :=
  exists_real_even_band.choose_spec

theorem realEvenBand_projection_apply (f : HR) :
    realEvenBand.bandProjection f = realRestriction evenProjection f :=
  DFunLike.congr_fun realEvenBand_projection f

theorem realEvenBand_mem_iff (f : HR) :
    f ∈ realEvenBand ↔ realRestriction evenProjection f = f := by
  constructor
  · intro hf
    rw [← realEvenBand_projection_apply]
    exact realEvenBand.bandProjection_eq_of_mem hf
  · intro hf
    rw [← hf]
    rw [← realEvenBand_projection_apply]
    exact realEvenBand.bandProjection_mem f

theorem realEvenBand_nontrivial : realEvenBand ≠ ⊥ ∧ realEvenBand ≠ ⊤ := by
  have hzero : LatticePositive (0 : Op ℂ H) := by
    intro f _
    change Nonnegative (0 : H)
    exact (MeasureTheory.Lp.coeFn_nonneg (0 : H)).mpr le_rfl
  have hone : LatticePositive (1 : Op ℂ H) := fun _ h => h
  constructor
  · intro hB
    apply evenProjection_nontrivial.1
    apply positive_ext_real evenProjection_positive hzero
    rw [realRestriction_zero]
    apply ContinuousLinearMap.ext
    intro f
    have hf : realRestriction evenProjection f ∈ realEvenBand := by
      rw [← realEvenBand_projection_apply]
      exact realEvenBand.bandProjection_mem f
    rw [hB, ProjectionBand.mem_bot] at hf
    exact hf
  · intro hB
    apply evenProjection_nontrivial.2
    apply positive_ext_real evenProjection_positive hone
    rw [realRestriction_one]
    apply ContinuousLinearMap.ext
    intro f
    exact (realEvenBand_mem_iff f).1 (by rw [hB]; exact ProjectionBand.mem_top)

theorem evenProjection_commutes_square :
    evenProjection * constructedOperator ^ 2 = constructedOperator ^ 2 * evenProjection := by
  have ha (x : H) : parityExtension (constructedOperator x) =
      -(constructedOperator (parityExtension x)) :=
    DFunLike.congr_fun (limit_anticommutes exists_stages.choose_spec) x
  have hsq (x : H) : parityExtension (constructedOperator (constructedOperator x)) =
      constructedOperator (constructedOperator (parityExtension x)) := by
    rw [ha, ha, map_neg, neg_neg]
  apply ContinuousLinearMap.ext
  intro f
  change (2 : ℂ)⁻¹ • (constructedOperator (constructedOperator f) +
    parityExtension (constructedOperator (constructedOperator f))) =
      constructedOperator (constructedOperator ((2 : ℂ)⁻¹ • (f + parityExtension f)))
  simp only [hsq, map_smul, map_add]

theorem realEvenBand_square_invariant :
    ClosedInvariant ((realRestriction constructedOperator) ^ 2)
      realEvenBand.toBand.toOrderIdeal.toSubmodule := by
  have hT := constructedOperator_spec.1
  have hP := evenProjection_positive
  constructor
  · have hset : (realEvenBand.toBand.toOrderIdeal.toSubmodule : Set HR) =
        {f | realRestriction evenProjection f = f} := by
      ext f
      exact realEvenBand_mem_iff f
    rw [hset]
    exact isClosed_eq (by fun_prop) continuous_id
  · apply (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).2
    intro f hf
    have hfix := (realEvenBand_mem_iff f).1 hf
    apply (realEvenBand_mem_iff _).2
    apply realInclusion_injective
    change realInclusion (realRestriction evenProjection
      (realRestriction constructedOperator (realRestriction constructedOperator f))) =
        realInclusion (realRestriction constructedOperator (realRestriction constructedOperator f))
    simp only [← (realRestriction_spec hP).1, ← (realRestriction_spec hT).1]
    have hc := DFunLike.congr_fun evenProjection_commutes_square (realInclusion f)
    change evenProjection (constructedOperator (constructedOperator (realInclusion f))) =
      constructedOperator (constructedOperator (evenProjection (realInclusion f))) at hc
    rw [(realRestriction_spec hP).1 f, hfix] at hc
    exact hc

/-- The real positive transitive quasinilpotent contraction has a square
with a proper nonzero closed invariant projection band. -/
theorem positive_real_square_band_counterexample :
    ∃ R : Op ℝ HR,
      Positive R.toLinearMap ∧ ‖R‖ ≤ 1 ∧ spectralRadius ℝ R = 0 ∧
      (∀ f ≠ 0, Cyclic R f) ∧
      ∃ B : ProjectionBand HR, B ≠ ⊥ ∧ B ≠ ⊤ ∧
        ClosedInvariant (R ^ 2) B.toBand.toOrderIdeal.toSubmodule := by
  exact ⟨realRestriction constructedOperator, real_restriction_corollary.1,
    real_restriction_corollary.2.1, real_restriction_corollary.2.2.1,
    real_restriction_corollary.2.2.2.2.2, realEvenBand,
    realEvenBand_nontrivial.1, realEvenBand_nontrivial.2,
    realEvenBand_square_invariant⟩

#print axioms positive_real_square_band_counterexample
#print axioms realEvenBand_square_invariant
#print axioms realEvenBand_nontrivial

end PositiveInvariantSubspace
