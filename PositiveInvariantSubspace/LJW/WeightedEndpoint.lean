import PositiveInvariantSubspace.LJW.FiniteTransfer

/-! Raw coordinates and weighted Schur bounds. The weight of EACH duplicate
is exactly half the old weight. Padding has zero action. This is not the
unweighted l2 norm of the original upstream project. -/
noncomputable section
open scoped BigOperators Matrix
namespace PositiveInvariantSubspace.LJW

section Weighted
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Both endpoint operator inequalities, with no division by a weight. -/
def EndpointBound (w : ι → ℝ) (A : Matrix ι ι ℂ) (M : ℝ) : Prop :=
  0 ≤ M ∧ (∀ i, (∑ j, ‖A i j‖) ≤ M) ∧
    ∀ j, (∑ i, w i * ‖A i j‖) ≤ M * w j

def rawL1 (w : ι → ℝ) (v : ι → ℂ) : ℝ := ∑ i, w i * ‖v i‖

theorem endpoint_zero (w : ι → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ i, 0 ≤ w i) : EndpointBound w 0 M := by
  exact ⟨hM, fun i => by simpa using hM, fun j => by simpa using mul_nonneg hM (hw j)⟩

theorem endpoint_mono {w : ι → ℝ} {A : Matrix ι ι ℂ} {M N : ℝ}
    (hw : ∀ i, 0 ≤ w i) (h : EndpointBound w A M) (hMN : M ≤ N) :
    EndpointBound w A N :=
  ⟨h.1.trans hMN, fun i => (h.2.1 i).trans hMN,
    fun j => (h.2.2 j).trans (mul_le_mul_of_nonneg_right hMN (hw j))⟩

/-- Finite weighted L1 operator bound. -/
theorem endpoint_rawL1 (w : ι → ℝ) (A : Matrix ι ι ℂ) (M : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hA : EndpointBound w A M) (v : ι → ℂ) :
    rawL1 w (A *ᵥ v) ≤ M * rawL1 w v := by
  classical
  unfold rawL1
  calc
    _ ≤ ∑ i, w i * ∑ j, ‖A i j‖ * ‖v j‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      rw [Matrix.mulVec_apply_eq_sum]
      simpa only [norm_mul] using
        (norm_sum_le (s := Finset.univ) (f := fun j => A i j * v j))
    _ = ∑ j, (∑ i, w i * ‖A i j‖) * ‖v j‖ := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ ≤ ∑ j, (M * w j) * ‖v j‖ := by
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hA.2.2 j) (norm_nonneg _))
    _ = _ := by simp only [Finset.mul_sum, mul_assoc]

/-- Finite L-infinity bound, phrased without a maximum of an empty type. -/
theorem endpoint_rawInf (w : ι → ℝ) (A : Matrix ι ι ℂ) (M C : ℝ)
    (hA : EndpointBound w A M) (hC : 0 ≤ C) (v : ι → ℂ)
    (hv : ∀ i, ‖v i‖ ≤ C) (i : ι) : ‖(A *ᵥ v) i‖ ≤ M * C := by
  classical
  rw [Matrix.mulVec_apply_eq_sum]
  calc
    _ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
      simpa only [norm_mul] using
        (norm_sum_le (s := Finset.univ) (f := fun j => A i j * v j))
    _ ≤ ∑ j, ‖A i j‖ * C := Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _))
    _ = (∑ j, ‖A i j‖) * C := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hA.2.1 i) hC

/-- Weighted transpose (conjugate transpose in raw coordinates). -/
def rawAdjoint (w : ι → ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j => ((w j / w i : ℝ) : ℂ) * star (A j i)

def rawPair (w : ι → ℝ) (v u : ι → ℂ) : ℂ :=
  ∑ i, (w i : ℂ) * v i * star (u i)

theorem rawAdjoint_pair (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (A : Matrix ι ι ℂ) (v u : ι → ℂ) :
    rawPair w (A *ᵥ v) u = rawPair w v (rawAdjoint w A *ᵥ u) := by
  classical
  simp only [rawPair, Matrix.mulVec_apply_eq_sum, rawAdjoint, star_sum,
    star_mul, star_star, show ∀ r : ℝ, star (r : ℂ) = (r : ℂ) from fun r => Complex.conj_ofReal r, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  have h : (w j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw j).ne'
  field_simp [h]
  <;> ring

theorem rawAdjoint_bound (w : ι → ℝ) (hw : ∀ i, 0 < w i)
    (A : Matrix ι ι ℂ) (M : ℝ) (hA : EndpointBound w A M) :
    EndpointBound w (rawAdjoint w A) M := by
  have norm_entry (i j : ι) : ‖rawAdjoint w A i j‖ = w j / w i * ‖A j i‖ := by
    rw [rawAdjoint, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (hw j).le (hw i).le), norm_star]
  refine ⟨hA.1, ?_, ?_⟩
  · intro i
    simp_rw [norm_entry, div_eq_mul_inv, show ∀ j : ι,
      w j * (w i)⁻¹ * ‖A j i‖ = (w i)⁻¹ * (w j * ‖A j i‖) by intro; ring]
    rw [← Finset.mul_sum]
    calc
      _ ≤ (w i)⁻¹ * (M * w i) :=
        mul_le_mul_of_nonneg_left (hA.2.2 i) (inv_nonneg.mpr (hw i).le)
      _ = M := by field_simp [(hw i).ne']
  · intro j
    have hterm (i : ι) : w i * ‖rawAdjoint w A i j‖ = w j * ‖A j i‖ := by
      rw [norm_entry]; field_simp [(hw i).ne']
    simp_rw [hterm]
    rw [← Finset.mul_sum, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hA.2.1 j) (hw j).le

/-- A disjoint pair of copies, with an arbitrary zero padding block.
The matrix is indexed by actual copy and fresh indices, rather than by a
Hilbert-space isometric inclusion. -/
def duplicateMatrix (A B : Matrix ι ι ℂ) : Matrix ((ι × Bool) ⊕ κ) ((ι × Bool) ⊕ κ) ℂ
  | .inl (i,s), .inl (j,t) => if s = t then (if s then B i j else A i j) else 0
  | _, _ => 0

def duplicateWeight (w : ι → ℝ) (fresh : κ → ℝ) : ((ι × Bool) ⊕ κ) → ℝ
  | .inl (i,_) => w i / 2
  | .inr j => fresh j

/-- The exact endpoint estimate is a maximum, not a sum over the copies. -/
theorem duplicate_bound (w : ι → ℝ) (fresh : κ → ℝ) (A B : Matrix ι ι ℂ) (M : ℝ)
    (hf : ∀ j, 0 ≤ fresh j) (hA : EndpointBound w A M) (hB : EndpointBound w B M) :
    EndpointBound (duplicateWeight w fresh) (duplicateMatrix A B) M := by
  classical
  refine ⟨hA.1, ?_, ?_⟩
  · rintro (⟨i,s⟩ | j)
    · cases s <;> simp [duplicateMatrix, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fintype.sum_bool, hA.2.1, hB.2.1]
    · simpa [duplicateMatrix] using hA.1
  · rintro (⟨j,s⟩ | j)
    · cases s <;> simp only [duplicateWeight, duplicateMatrix, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false,
        if_true, if_false, norm_zero, mul_zero, zero_add, add_zero, Finset.sum_const_zero]
      · have h := hA.2.2 j
        calc
          _ = (∑ i, w i * ‖A i j‖) / 2 := by
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
          _ ≤ (M * w j) / 2 := div_le_div_of_nonneg_right h (by norm_num)
          _ = _ := by ring
      · have h := hB.2.2 j
        calc
          _ = (∑ i, w i * ‖B i j‖) / 2 := by
            rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
          _ ≤ (M * w j) / 2 := div_le_div_of_nonneg_right h (by norm_num)
          _ = _ := by ring
    · simpa [duplicateMatrix, duplicateWeight] using mul_nonneg hA.1 (hf j)

/-- Raw duplication (the values, not the normalized Hilbert coordinates). -/
def duplicateVector (v : ι → ℂ) : ((ι × Bool) ⊕ κ) → ℂ
  | .inl (i,_) => v i
  | .inr _ => 0

theorem duplicate_rawL1 (w : ι → ℝ) (fresh : κ → ℝ) (v : ι → ℂ) :
    rawL1 (duplicateWeight w fresh) (duplicateVector (κ := κ) v) = rawL1 w v := by
  classical
  simp only [rawL1, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    duplicateWeight, duplicateVector, norm_zero, mul_zero, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem duplicate_intertwine (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    duplicateMatrix (κ := κ) A A *ᵥ duplicateVector v = duplicateVector (A *ᵥ v) := by
  classical
  funext i
  rcases i with ⟨i,s⟩ | j
  · cases s <;> simp [Matrix.mulVec_apply_eq_sum, duplicateMatrix, duplicateVector,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  · simp [Matrix.mulVec_apply_eq_sum, duplicateMatrix, duplicateVector]

end Weighted
end PositiveInvariantSubspace.LJW
