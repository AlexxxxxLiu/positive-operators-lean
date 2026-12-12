import PositiveInvariantSubspace.BipartiteSquare

/-! The eigenspace projections of the constructed involution preserve the
usual pointwise positive cone. This is proved from the actual positive level
approximations, not assumed for an abstract anticommuting involution. -/

noncomputable section
open Filter
open scoped Topology ComplexOrder

namespace PositiveInvariantSubspace

def evenFinite (d : ℕ) : MatrixOp d := (2 : ℂ)⁻¹ • (1 + parityOp d)
def oddFinite (d : ℕ) : MatrixOp d := (2 : ℂ)⁻¹ • (1 - parityOp d)

theorem evenFinite_apply {d : ℕ} (v : K d) (i : Fin d) :
    evenFinite d v i = if i.val % 2 = 0 then v i else 0 := by
  change (2 : ℂ)⁻¹ * (v i + parityOp d v i) = _
  rw [parityOp_apply]
  unfold paritySign
  split <;> simp <;> ring

theorem oddFinite_apply {d : ℕ} (v : K d) (i : Fin d) :
    oddFinite d v i = if i.val % 2 = 0 then 0 else v i := by
  change (2 : ℂ)⁻¹ * (v i - parityOp d v i) = _
  rw [parityOp_apply]
  unfold paritySign
  split <;> simp <;> ring

def evenProjection : Op ℂ H := (2 : ℂ)⁻¹ • (1 + parityExtension)
def oddProjection : Op ℂ H := (2 : ℂ)⁻¹ • (1 - parityExtension)

theorem evenProjection_act (n : ℕ) (v : Level n) :
    evenProjection (realize n v) = realize n (evenFinite (dim n) v) := by
  change (2 : ℂ)⁻¹ • (realize n v + parityExtension (realize n v)) = _
  rw [parityExtension_act, ← map_add, ← map_smul]
  rfl

theorem oddProjection_act (n : ℕ) (v : Level n) :
    oddProjection (realize n v) = realize n (oddFinite (dim n) v) := by
  change (2 : ℂ)⁻¹ • (realize n v - parityExtension (realize n v)) = _
  rw [parityExtension_act, ← map_sub, ← map_smul]
  rfl

theorem evenProjection_positive : LatticePositive evenProjection := by
  intro f hf
  have hlim := (projection_spec 0).2.2.2.2.2 f
  apply positive_cones_closed.1.mem_of_tendsto
    ((evenProjection.continuous.tendsto f).comp hlim)
  apply Filter.Eventually.of_forall
  intro n
  change Nonnegative (evenProjection (realize n ((realize n).adjoint f)))
  rw [evenProjection_act]
  apply ((realize_cone n).1 _).2
  intro i
  rw [evenFinite_apply]
  split
  · exact (realize_cone n).2 f hf i
  · exact le_rfl

theorem oddProjection_positive : LatticePositive oddProjection := by
  intro f hf
  have hlim := (projection_spec 0).2.2.2.2.2 f
  apply positive_cones_closed.1.mem_of_tendsto
    ((oddProjection.continuous.tendsto f).comp hlim)
  apply Filter.Eventually.of_forall
  intro n
  change Nonnegative (oddProjection (realize n ((realize n).adjoint f)))
  rw [oddProjection_act]
  apply ((realize_cone n).1 _).2
  intro i
  rw [oddFinite_apply]
  split
  · exact le_rfl
  · exact (realize_cone n).2 f hf i

theorem parity_projections_complementary : evenProjection + oddProjection = 1 := by
  unfold evenProjection oddProjection
  module

theorem positive_transitive_bipartite_order_contraction :
    ∃ T U : Op ℂ H,
      LatticePositive T ∧ ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
      (∀ f ≠ 0, Cyclic T f) ∧ Isometry U ∧ U * U = 1 ∧
      U * T = -(T * U) ∧
      LatticePositive ((2 : ℂ)⁻¹ • (1 + U)) ∧
      LatticePositive ((2 : ℂ)⁻¹ • (1 - U)) ∧
      (∃ x : H, x ≠ 0 ∧ U x = x) ∧ (∃ y : H, y ≠ 0 ∧ U y = -y) := by
  obtain ⟨hp, hn, hq, hc⟩ := constructedOperator_spec
  exact ⟨constructedOperator, parityExtension, hp, hn, hq, hc,
    parityExtension_isometry, parityExtension_square,
    limit_anticommutes exists_stages.choose_spec,
    evenProjection_positive, oddProjection_positive, parityExtension_both_signs⟩

#print axioms positive_transitive_bipartite_order_contraction

end PositiveInvariantSubspace
