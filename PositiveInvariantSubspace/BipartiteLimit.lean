import PositiveInvariantSubspace

/-!
The modified positive construction has a compatible sign involution at every
finite level. This file extends that involution to the actual Lebesgue Hilbert
space and proves anticommutation with the constructed transitive operator.

The source project is pinned separately. Its companion count has been changed
from max 2 d to max 3 d; the new finite invariants are proved in Step and Levels.
-/

noncomputable section
open Filter
open scoped Topology ComplexOrder

namespace PositiveInvariantSubspace

def paritySign (i : ℕ) : ℂ := if i % 2 = 0 then 1 else -1

def parityOp (d : ℕ) : MatrixOp d :=
  matrixOperator fun i j => if i = j then paritySign i.val else 0

theorem parityOp_apply {d : ℕ} (v : K d) (i : Fin d) :
    parityOp d v i = paritySign i.val * v i := by
  change (∑ j : Fin d, (if i = j then paritySign i.val else 0) * v j) = _
  simp

theorem paritySign_norm (i : ℕ) : ‖paritySign i‖ = 1 := by
  unfold paritySign
  split <;> simp

theorem parityOp_norm_map {d : ℕ} (v : K d) : ‖parityOp d v‖ = ‖v‖ := by
  have hs : ‖parityOp d v‖ ^ 2 = ‖v‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, parityOp_apply, norm_mul, paritySign_norm]
  nlinarith [norm_nonneg (parityOp d v), norm_nonneg v]

theorem parityOp_involutive {d : ℕ} (v : K d) : parityOp d (parityOp d v) = v := by
  apply PiLp.ext
  intro i
  simp only [parityOp_apply]
  unfold paritySign
  split <;> simp

theorem parityOp_basis {d : ℕ} (i : Fin d) :
    parityOp d (basisVector i) = paritySign i.val • basisVector i := by
  apply PiLp.ext
  intro j
  rw [parityOp_apply]
  by_cases h : j = i
  · subst j
    simp [basisVector, PiLp.single_apply]
  · simp [basisVector, PiLp.single_apply, h, Ne.symm h]

theorem bipartite_anticommutes {d : ℕ} {A : MatrixOp d} (hA : Bipartite A) (v : K d) :
    parityOp d (A v) = -(A (parityOp d v)) := by
  have he (i j : Fin d) :
      paritySign i.val * entry A i j = -(entry A i j * paritySign j.val) := by
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · rw [hA i j (hi.trans hj.symm)]
      simp
    · simp [paritySign, hi, hj]
    · simp [paritySign, hi, hj]
    · have hij : i.val % 2 = j.val % 2 := by omega
      rw [hA i j hij]
      simp
  apply PiLp.ext
  intro i
  change parityOp d (A v) i = -(A (parityOp d v) i)
  rw [parityOp_apply, apply_eq_sum_entry, apply_eq_sum_entry]
  simp only [parityOp_apply]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  calc
    paritySign i.val * (v j * entry A i j)
        = v j * (paritySign i.val * entry A i j) := by ring
    _ = v j * -(entry A i j * paritySign j.val) := by rw [he]
    _ = -((paritySign j.val * v j) * entry A i j) := by ring

theorem copy_parity {d : ℕ} (hd : d % 2 = 1) (b : Bool) (i : Fin d) :
    ((if b then (standardCopies d).plus else (standardCopies d).minus) i).val % 2 =
      i.val % 2 := by
  cases b with
  | false => rfl
  | true =>
    change (d + 1 + i.val * blocks d + 0) % 2 = i.val % 2
    simp [Nat.add_mod, Nat.mul_mod, hd, blocks_odd hd]

theorem parity_coordMap {d D : ℕ} (e : Fin d ↪ Fin D)
    (he : ∀ i, (e i).val % 2 = i.val % 2) (v : K d) :
    parityOp D (coordMap e v) = coordMap e (parityOp d v) := by
  apply PiLp.ext
  intro j
  rw [parityOp_apply, coordMap_push, coordMap_push, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hij : e i = j
  · subst j
    simp [parityOp_apply, paritySign, he]
  · simp [hij]

theorem parity_pull {d D : ℕ} (e : Fin d ↪ Fin D)
    (he : ∀ i, (e i).val % 2 = i.val % 2) (v : K D) :
    (coordMap e).adjoint (parityOp D v) = parityOp d ((coordMap e).adjoint v) := by
  apply PiLp.ext
  intro i
  simp [coordMap_pull, parityOp_apply, paritySign, he]

theorem dimension_odd (n : ℕ) : dim n % 2 = 1 :=
  (stage_bipartite exists_stages.choose_spec n).1

theorem parity_inclusion (n : ℕ) (v : Level n) :
    parityOp (dim (n + 1)) (inclusion n v) = inclusion n (parityOp (dim n) v) := by
  have hp (b : Bool) (x : Level n) :
      parityOp (dim (n+1)) ((standardCopies (dim n)).J b x) =
        (standardCopies (dim n)).J b (parityOp (dim n) x) := by
    cases b with
    | false => exact parity_coordMap _ (copy_parity (dimension_odd n) false) x
    | true => exact parity_coordMap _ (copy_parity (dimension_odd n) true) x
  change parityOp _ ((Real.sqrt 2)⁻¹ •
    ((standardCopies (dim n)).J false v + (standardCopies (dim n)).J true v)) = _
  rw (transparency := .default) [ContinuousLinearMap.map_smul_of_tower, map_add, hp, hp]
  rfl

private theorem sign_level_succ (n : ℕ) (v : Level n) :
    realize (n+1) (inclusion n v) = realize n v :=
  DFunLike.congr_fun (realize_spec n).2.2.2 v

private theorem sign_range_mono : Monotone (fun n => Set.range (realize n)) :=
  monotone_nat_of_le_succ (fun n _ ⟨v, hv⟩ =>
    ⟨inclusion n v, (sign_level_succ n v).trans hv⟩)

private theorem sign_tail_dense (n : ℕ) : Dense (⋃ k, Set.range (realize (n+k))) := by
  apply levels_dense.mono
  intro x hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨k, sign_range_mono (Nat.le_add_left k n) hk⟩

private def parityGraph (n : ℕ) : Submodule ℂ (H × H) :=
  LinearMap.range ((realize n).toLinearMap.prod
    ((realize n).comp (parityOp (dim n))).toLinearMap)

private theorem parityGraph_mono : Monotone parityGraph := by
  apply monotone_nat_of_le_succ
  rintro n _ ⟨v, rfl⟩
  refine ⟨inclusion n v, Prod.ext (sign_level_succ _ _) ?_⟩
  change realize (n+1) (parityOp _ (inclusion n v)) = _
  rw [parity_inclusion, sign_level_succ]
  rfl

theorem exists_parity_extension :
    ∃ U : Op ℂ H, ∀ n (v : Level n),
      U (realize n v) = realize n (parityOp (dim n) v) := by
  let G := ⨆ n, parityGraph n
  let e := (LinearMap.fst ℂ H H).comp G.subtype
  let f := (LinearMap.snd ℂ H H).comp G.subtype
  have point (n : ℕ) (v : Level n) :
      (realize n v, realize n (parityOp (dim n) v)) ∈ G :=
    le_iSup parityGraph n (show _ ∈ parityGraph n from ⟨v, rfl⟩)
  have he : DenseRange e := by
    apply levels_dense.mono
    intro x hx
    obtain ⟨n, v, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨_, point n v⟩, rfl⟩
  have hb (z : G) : ‖f z‖ ≤ 1 * ‖e z‖ := by
    obtain ⟨n, v, hv⟩ :=
      (Submodule.mem_iSup_of_directed _ parityGraph_mono.directed_le).mp z.property
    change ‖z.val.2‖ ≤ 1 * ‖z.val.1‖
    rw [← hv]
    change ‖realize n (parityOp (dim n) v)‖ ≤ 1 * ‖realize n v‖
    have iso := (AddMonoidHomClass.isometry_iff_norm (realize n)).mp (realize_spec n).1
    rw [iso, iso, parityOp_norm_map, one_mul]
  exact ⟨f.extendOfNorm e, fun n v =>
    LinearMap.extendOfNorm_eq he ⟨1, hb⟩ (⟨_, point n v⟩ : G)⟩

def parityExtension : Op ℂ H := exists_parity_extension.choose

theorem parityExtension_act (n : ℕ) (v : Level n) :
    parityExtension (realize n v) = realize n (parityOp (dim n) v) :=
  exists_parity_extension.choose_spec n v

theorem parityExtension_isometry : Isometry parityExtension := by
  apply (AddMonoidHomClass.isometry_iff_norm parityExtension).2
  apply levels_dense.induction
    (P := fun x => ‖parityExtension x‖ = ‖x‖) _
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro x hx
  obtain ⟨n, v, rfl⟩ := Set.mem_iUnion.mp hx
  rw [parityExtension_act]
  have iso := (AddMonoidHomClass.isometry_iff_norm (realize n)).mp (realize_spec n).1
  rw [iso, iso, parityOp_norm_map]

theorem parityExtension_square : parityExtension * parityExtension = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply levels_dense.induction (P := fun x => parityExtension (parityExtension x) = x) _
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro x hx
  obtain ⟨n, v, rfl⟩ := Set.mem_iUnion.mp hx
  rw [parityExtension_act, parityExtension_act, parityOp_involutive]

theorem alpha_anticommutes {d : ℕ} (hd : d % 2 = 1) (A : MatrixOp d)
    (hA : ∀ v, parityOp d (A v) = -(A (parityOp d v))) (v : K (stepDim d)) :
    parityOp (stepDim d) ((standardCopies d).alpha A v) =
      -((standardCopies d).alpha A (parityOp (stepDim d) v)) := by
  have push (b : Bool) (x : K d) :
      parityOp (stepDim d) ((standardCopies d).J b x) =
        (standardCopies d).J b (parityOp d x) := by
    cases b with
    | false => exact parity_coordMap _ (copy_parity hd false) x
    | true => exact parity_coordMap _ (copy_parity hd true) x
  have pull (b : Bool) :
      ((standardCopies d).J b).adjoint (parityOp (stepDim d) v) =
        parityOp d (((standardCopies d).J b).adjoint v) := by
    cases b with
    | false => exact parity_pull _ (copy_parity hd false) v
    | true => exact parity_pull _ (copy_parity hd true) v
  change parityOp _ ((standardCopies d).J false (A (((standardCopies d).J false).adjoint v)) +
    (standardCopies d).J true (A (((standardCopies d).J true).adjoint v))) = _
  rw [map_add, push, push, hA, hA]
  change _ = -((standardCopies d).J false
    (A (((standardCopies d).J false).adjoint (parityOp _ v))) +
      (standardCopies d).J true (A (((standardCopies d).J true).adjoint (parityOp _ v))))
  rw [pull, pull]
  simp [map_neg]
  abel

theorem iterAlpha_anticommutes (n : ℕ) (A : LevelOp n) (hA : Bipartite A)
    (k : ℕ) (v : Level (n+k)) :
    parityOp (dim (n+k)) (iterAlpha n A k v) =
      -(iterAlpha n A k (parityOp (dim (n+k)) v)) := by
  induction k with
  | zero => exact bipartite_anticommutes hA v
  | succ k ih =>
    exact alpha_anticommutes (dimension_odd (n+k)) (iterAlpha n A k) ih v

theorem hat_anticommutes (n : ℕ) (A : LevelOp n) (hA : Bipartite A) :
    parityExtension * hat n A = -(hat n A * parityExtension) := by
  apply ContinuousLinearMap.ext
  intro x
  apply (sign_tail_dense n).induction
    (P := fun x => parityExtension (hat n A x) = -(hat n A (parityExtension x))) _
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro x hx
  obtain ⟨k, v, rfl⟩ := Set.mem_iUnion.mp hx
  rw [(hat_spec n A).1 k, parityExtension_act, parityExtension_act, (hat_spec n A).1 k,
    iterAlpha_anticommutes n A hA k, map_neg]

theorem limit_anticommutes {s : Stages} (hs : Admissible s) :
    parityExtension * limitOp hs = -(limitOp hs * parityExtension) := by
  have hlim := (limit_spec hs).1
  have hleft : Tendsto (fun n => parityExtension * hat n (s.t n)) atTop
      (𝓝 (parityExtension * limitOp hs)) := tendsto_const_nhds.mul hlim
  have hright : Tendsto (fun n => -(hat n (s.t n) * parityExtension)) atTop
      (𝓝 (-(limitOp hs * parityExtension))) := (hlim.mul tendsto_const_nhds).neg
  have heq : (fun n => parityExtension * hat n (s.t n)) =
      (fun n => -(hat n (s.t n) * parityExtension)) := by
    funext n
    exact hat_anticommutes n (s.t n) (stage_bipartite hs n).2
  rw [← heq] at hright
  exact tendsto_nhds_unique hleft hright

theorem parityExtension_both_signs :
    (∃ x : H, x ≠ 0 ∧ parityExtension x = x) ∧
    (∃ y : H, y ≠ 0 ∧ parityExtension y = -y) := by
  let i₀ : Fin (dim 1) := ⟨0, by decide⟩
  let i₁ : Fin (dim 1) := ⟨1, by decide⟩
  have hne (i : Fin (dim 1)) : realize 1 (basisVector i) ≠ 0 := by
    intro h
    have hz : basisVector i = (0 : Level 1) :=
      (realize_spec 1).1.injective (h.trans (map_zero _).symm)
    have he := congrArg (fun v : Level 1 => v i) hz
    simpa [basisVector, PiLp.single_apply] using he
  constructor
  · refine ⟨realize 1 (basisVector i₀), hne i₀, ?_⟩
    rw [parityExtension_act, parityOp_basis]
    simp [paritySign, i₀]
  · refine ⟨realize 1 (basisVector i₁), hne i₁, ?_⟩
    rw [parityExtension_act, parityOp_basis]
    simp [paritySign, i₁]

/-- A complete existence statement for the same actual positive transitive
quasinilpotent contraction and a nontrivial unitary involution that
anticommutes with it. The two signs ensure the grading is not scalar. -/
theorem positive_transitive_bipartite_contraction :
    ∃ T U : Op ℂ H,
      LatticePositive T ∧ ‖T‖ ≤ 1 ∧ spectralRadius ℂ T = 0 ∧
      (∀ f ≠ 0, Cyclic T f) ∧ Isometry U ∧ U * U = 1 ∧
      U * T = -(T * U) ∧
      (∃ x : H, x ≠ 0 ∧ U x = x) ∧ (∃ y : H, y ≠ 0 ∧ U y = -y) := by
  obtain ⟨hp, hn, hq, hc⟩ := constructedOperator_spec
  exact ⟨constructedOperator, parityExtension, hp, hn, hq, hc,
    parityExtension_isometry, parityExtension_square,
    limit_anticommutes exists_stages.choose_spec, parityExtension_both_signs⟩

#print axioms positive_transitive_bipartite_contraction

end PositiveInvariantSubspace
