import PositiveInvariantSubspace.BipartiteLimit

/-! The positive transitive operator has an intransitive square.
This file asserts ordinary closed invariant subspaces. It makes no formal
claim about measurable multiplier realization or the full invariant-band
lattice of other powers. -/

noncomputable section
namespace PositiveInvariantSubspace

theorem square_invariant_from_anticommutation (T U : Op ℂ H)
    (hanti : U * T = -(T * U))
    (hplus : ∃ x : H, x ≠ 0 ∧ U x = x)
    (hminus : ∃ y : H, y ≠ 0 ∧ U y = -y) :
    ∃ M : Submodule ℂ H, ClosedInvariant (T ^ 2) M ∧ M ≠ ⊥ ∧ M ≠ ⊤ := by
  let M : Submodule ℂ H := LinearMap.ker (U - 1).toLinearMap
  have mem (z : H) : z ∈ M ↔ U z = z := by
    simp [M, LinearMap.mem_ker, sub_eq_zero]
  have anti (z : H) : U (T z) = -(T (U z)) := by
    have h := DFunLike.congr_fun hanti z
    simpa [mul_apply_eq_comp] using h
  refine ⟨M, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (U - 1).isClosed_ker
  · apply (Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mpr
    intro z hz
    apply (mem _).mpr
    have hz' := (mem z).mp hz
    change U (T (T z)) = T (T z)
    rw [anti, anti, map_neg, neg_neg, hz']
  · intro hM
    obtain ⟨x, hx, hu⟩ := hplus
    have hm := (mem x).mpr hu
    exact hx (by simpa [hM] using hm)
  · intro hM
    obtain ⟨y, hy, hu⟩ := hminus
    have hm : y ∈ M := by simp [hM]
    have he : -y = y := hu.symm.trans ((mem y).mp hm)
    have hz : (2 : ℂ) • y = 0 := by
      calc
        (2 : ℂ) • y = y + y := two_smul ℂ y
        _ = y + (-y) := congrArg (fun z => y + z) he.symm
        _ = 0 := add_neg_cancel y
    exact hy ((smul_eq_zero.mp hz).resolve_left (by norm_num))

/-- A positive quasinilpotent contraction on the actual complex Lebesgue
L² space is transitive, while its square has a proper nonzero closed
invariant subspace. All witnesses are constructed inside the modified
source development, with no operator or grading hypothesis supplied. -/
theorem positive_square_counterexample :
    ∃ T : Op ℂ H, LatticePositive T ∧ ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
      (∀ M : Submodule ℂ H, ClosedInvariant T M → M = ⊥ ∨ M = ⊤) ∧
      ∃ M : Submodule ℂ H, ClosedInvariant (T ^ 2) M ∧ M ≠ ⊥ ∧ M ≠ ⊤ := by
  obtain ⟨T, U, hp, hn, hq, hc, _, _, ha, hplus, hminus⟩ :=
    positive_transitive_bipartite_contraction
  exact ⟨T, hp, hn, hq, (cyclic_iff_trivial_invariants T).mp hc,
    square_invariant_from_anticommutation T U ha hplus hminus⟩

#print axioms positive_square_counterexample

end PositiveInvariantSubspace
