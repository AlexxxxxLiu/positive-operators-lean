import PositiveInvariantSubspace.Levels
import PositiveInvariantSubspace.LJW.Consequences
import PositiveInvariantSubspace.LJW.ChainCore
import PositiveInvariantSubspace.LJW.WeightedEndpoint

/- Work25 source file: WeightedLp.lean -/

/-! Finite real-exponent Schur estimate for the raw-coordinate tower.
This supplies the finite-p norm inequality by Jensen, not interpolation of
cyclicity. The actual Lebesgue norm identification is a separate step.
Source draft, not an executed Lean verification. -/
noncomputable section
open scoped BigOperators Matrix
namespace PositiveInvariantSubspace.LJW

section Jensen
variable {ι : Type*} [Fintype ι]

/-- Subprobability Jensen, with the missing mass assigned to the point zero. -/
theorem subprobability_rpow (r : ℝ) (hr : 1 ≤ r) (c x : ι → ℝ)
    (hc : ∀ j, 0 ≤ c j) (hx : ∀ j, 0 ≤ x j)
    (hs : ∑ j, c j ≤ 1) :
    (∑ j, c j * x j) ^ r ≤ ∑ j, c j * x j ^ r := by
  classical
  let w : ι ⊕ Unit → ℝ := Sum.elim c (fun _ => 1 - ∑ j, c j)
  let y : ι ⊕ Unit → ℝ := Sum.elim x (fun _ => 0)
  have hw (j : ι ⊕ Unit) : 0 ≤ w j := by
    cases j with
    | inl j => exact hc j
    | inr j => exact sub_nonneg.mpr hs
  have hy (j : ι ⊕ Unit) : y j ∈ Set.Ici (0 : ℝ) := by
    cases j with
    | inl j => exact hx j
    | inr j => exact (le_refl (0 : ℝ))
  have hsum : ∑ j, w j = 1 := by
    rw [Fintype.sum_sum_type]
    simp [w]
  have hj := (convexOn_rpow hr).map_sum_le
    (t := Finset.univ) (w := w) (p := y)
    (fun j _ => hw j) hsum (fun j _ => hy j)
  have hr0 : r ≠ 0 := by linarith
  simpa [smul_eq_mul, Fintype.sum_sum_type, w, y, Real.zero_rpow hr0] using hj

/-- One row of a common endpoint contraction gives a Jensen bound. -/
theorem endpoint_rpow_row (w : ι → ℝ) (A : Matrix ι ι ℂ) (r M : ℝ)
    (hr : 1 ≤ r) (hA : EndpointBound w A M) (hM : 0 < M)
    (v : ι → ℂ) (i : ι) :
    ‖(A *ᵥ v) i‖ ^ r ≤ M ^ r * ∑ j, (‖A i j‖ / M) * ‖v j‖ ^ r := by
  classical
  let c : ι → ℝ := fun j => ‖A i j‖ / M
  have hc (j : ι) : 0 ≤ c j := div_nonneg (norm_nonneg _) hM.le
  have hsum : ∑ j, c j ≤ 1 := by
    dsimp [c]
    rw [← Finset.sum_div, div_le_iff₀ hM, one_mul]
    exact hA.2.1 i
  have htri : ‖(A *ᵥ v) i‖ ≤ ∑ j, ‖A i j‖ * ‖v j‖ := by
    rw [Matrix.mulVec_apply_eq_sum]
    simpa only [norm_mul] using (norm_sum_le (s := Finset.univ) (f := fun j => A i j * v j))
  have he : (∑ j, ‖A i j‖ * ‖v j‖) = M * ∑ j, c j * ‖v j‖ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [c]
    field_simp
  have hn : 0 ≤ ∑ j, c j * ‖v j‖ :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (hc j) (norm_nonneg _))
  calc
    _ ≤ (∑ j, ‖A i j‖ * ‖v j‖) ^ r :=
      Real.rpow_le_rpow (norm_nonneg _) htri (by linarith)
    _ = M ^ r * (∑ j, c j * ‖v j‖) ^ r := by rw [he, Real.mul_rpow hM.le hn]
    _ ≤ M ^ r * ∑ j, c j * ‖v j‖ ^ r :=
      mul_le_mul_of_nonneg_left (subprobability_rpow r hr c (fun j => ‖v j‖) hc
        (fun j => norm_nonneg _) hsum) (Real.rpow_nonneg hM.le _)

/-- The actual weighted p-th moment bound, uniformly for every real p≥1.
No Hilbert norm or unweighted sequence norm is involved. -/
theorem endpoint_weighted_moment (w : ι → ℝ) (A : Matrix ι ι ℂ) (r M : ℝ)
    (hr : 1 ≤ r) (hw : ∀ i, 0 ≤ w i) (hA : EndpointBound w A M)
    (v : ι → ℂ) :
    (∑ i, w i * ‖(A *ᵥ v) i‖ ^ r) ≤ M ^ r * ∑ j, w j * ‖v j‖ ^ r := by
  classical
  by_cases hM : M = 0
  · have hz (i j : ι) : A i j = 0 := by
      apply norm_eq_zero.mp
      apply le_antisymm _ (norm_nonneg _)
      have hrow := hA.2.1 i
      rw [hM] at hrow
      exact (Finset.single_le_sum (f := fun k => ‖A i k‖)
        (fun k _ => norm_nonneg _) (Finset.mem_univ j)).trans hrow
    have hAz : A = 0 := Matrix.ext fun i j => hz i j
    simp [hAz, hM, Real.zero_rpow (show r ≠ 0 by linarith)]
  · have hMp : 0 < M := lt_of_le_of_ne hA.1 (Ne.symm hM)
    have hcol (j : ι) : (∑ i, w i * (‖A i j‖ / M)) ≤ w j := by
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div, div_le_iff₀ hMp, mul_comm (w j)]
      exact hA.2.2 j
    have hex :
        (∑ i, w i * (M ^ r * ∑ j, (‖A i j‖ / M) * ‖v j‖ ^ r)) =
          M ^ r * ∑ j, (∑ i, w i * (‖A i j‖ / M)) * ‖v j‖ ^ r := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    calc
      _ ≤ ∑ i, w i * (M ^ r * ∑ j, (‖A i j‖ / M) * ‖v j‖ ^ r) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
          (endpoint_rpow_row w A r M hr hA hMp v i) (hw i))
      _ = _ := hex
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (hcol j) (Real.rpow_nonneg (norm_nonneg _) _)))
        (Real.rpow_nonneg hMp.le _)

end Jensen
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: CellTower.lean -/

/-! Actual unit-interval geometry for arbitrary finite enlargement dimensions.
The older L2 tower used a particular companion size and coordinate order.
Here the slot equivalence is data, allowing the new CRT chains and companion
sizes, but the partitions, bisections and measure claims are proved. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
namespace PositiveInvariantSubspace.LJW

structure CellLayout where
  d : ℕ → ℕ
  extra : ℕ → ℕ
  d_zero : d 0 = 1
  extra_pos : ∀ n, 0 < extra n
  slots : ∀ n, ((Fin (d n) × Bool) ⊕ Fin (extra n)) ≃ Fin (d (n+1))

def towerDim (extra : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * towerDim extra n + extra n

/-- One possible actual layout; the finite matrix construction can instead
supply its own ordering equivalences for the same slot types. -/
def standardLayout (extra : ℕ → ℕ) (hp : ∀ n, 0 < extra n) : CellLayout where
  d := towerDim extra
  extra := extra
  d_zero := rfl
  extra_pos := hp
  slots n := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; simp [towerDim, Nat.mul_comm])

def towerCut (n : ℕ) : ℝ := 1 - (1/2 : ℝ) ^ (n+1)

theorem towerCut_bounds (n : ℕ) : 0 ≤ towerCut n ∧ towerCut n < 1 := by
  unfold towerCut
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)),
    sub_lt_self _ (by positivity)⟩

theorem towerCut_step (n : ℕ) : towerCut (n+1) - towerCut n = (1/2 : ℝ) ^ (n+2) := by
  unfold towerCut
  change (1 - (1/2 : ℝ) ^ ((n+1)+1)) - (1 - (1/2 : ℝ) ^ (n+1)) = (1/2 : ℝ) ^ ((n+1)+1)
  simp only [pow_succ (1/2 : ℝ) (n+1)]
  ring

theorem towerCut_lt (n : ℕ) : towerCut n < towerCut (n+1) := by
  have h := towerCut_step n
  have h' : 0 < (1/2 : ℝ) ^ (n+2) := by positivity
  linarith

def towerWidth (g : CellLayout) (n : ℕ) : ℝ :=
  (towerCut (n+1) - towerCut n) / g.extra n

theorem towerWidth_pos (g : CellLayout) (n : ℕ) : 0 < towerWidth g n := by
  unfold towerWidth
  exact div_pos (sub_pos.mpr (towerCut_lt n)) (by exact_mod_cast g.extra_pos n)

theorem towerWidth_mul (g : CellLayout) (n : ℕ) :
    (g.extra n : ℝ) * towerWidth g n = towerCut (n+1) - towerCut n := by
  have hn : (g.extra n : ℝ) ≠ 0 := by exact_mod_cast (g.extra_pos n).ne'
  unfold towerWidth
  field_simp [hn]
  <;> ring

def towerFresh (g : CellLayout) (n : ℕ) (r : Fin (g.extra n)) : Cell :=
  ⟨towerCut n + r.val * towerWidth g n, towerCut n + (r.val+1 : ℝ) * towerWidth g n⟩

def towerCell (g : CellLayout) : (n : ℕ) → Fin (g.d n) → Cell
  | 0, _ => ⟨0,1/2⟩
  | n+1, i => ((g.slots n).symm i).elim
      (fun p => (towerCell g n p.1).half p.2) (towerFresh g n)

@[simp] theorem towerCell_old (g : CellLayout) (n : ℕ) (i : Fin (g.d n)) (b : Bool) :
    towerCell g (n+1) (g.slots n (.inl (i,b))) = (towerCell g n i).half b := by
  simp [towerCell]

@[simp] theorem towerCell_fresh (g : CellLayout) (n : ℕ) (j : Fin (g.extra n)) :
    towerCell g (n+1) (g.slots n (.inr j)) = towerFresh g n j := by
  simp [towerCell]

def cellInside (c : Cell) (x : ℝ) : Prop := c.left ≤ x ∧ x < c.right

theorem half_subset_inside (c : Cell) (b : Bool) {x : ℝ}
    (hx : cellInside (c.half b) x) (hc : c.left < c.right) : cellInside c x := by
  cases b <;> simp [cellInside, Cell.half] at * <;> constructor <;> linarith [hx.1,hx.2]

theorem half_unique_inside (c : Cell) {x : ℝ} (hx : cellInside c x) :
    ∃! b : Bool, cellInside (c.half b) x := by
  obtain ⟨hl,hu⟩ := hx
  by_cases h : x < (c.left+c.right)/2
  · refine ⟨false, ⟨hl,h⟩, ?_⟩
    intro b hb; cases b <;> first | rfl | exact False.elim (not_le.mpr h hb.1)
  · refine ⟨true, ⟨le_of_not_gt h,hu⟩, ?_⟩
    intro b hb; cases b <;> first | rfl | exact False.elim (h hb.2)

theorem towerFresh_bounds (g : CellLayout) (n : ℕ) (r : Fin (g.extra n)) :
    towerCut n ≤ (towerFresh g n r).left ∧
    (towerFresh g n r).left < (towerFresh g n r).right ∧
    (towerFresh g n r).right ≤ towerCut (n+1) := by
  have hw := towerWidth_pos g n
  have hr : (r.val : ℝ)+1 ≤ g.extra n := by exact_mod_cast r.isLt
  refine ⟨?_, ?_, ?_⟩
  · dsimp [towerFresh]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r.val) hw.le]
  · dsimp [towerFresh]; linarith
  · dsimp [towerFresh]
    linarith [towerWidth_mul g n, mul_le_mul_of_nonneg_right hr hw.le]

theorem towerFresh_unique (g : CellLayout) (n : ℕ) (x : ℝ)
    (hl : towerCut n ≤ x) (hu : x < towerCut (n+1)) :
    ∃! r : Fin (g.extra n), cellInside (towerFresh g n r) x := by
  let t := (x-towerCut n)/towerWidth g n
  have hw := towerWidth_pos g n
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hw.le
  have ht' : t < g.extra n := (div_lt_iff₀ hw).2 (by linarith [towerWidth_mul g n])
  have criterion (r : Fin (g.extra n)) : cellInside (towerFresh g n r) x ↔
      (r.val : ℝ) ≤ t ∧ t < (r.val : ℝ)+1 := by
    unfold cellInside towerFresh
    change (_ ≤ _ ∧ _ < _) ↔ (_ ≤ _/_ ∧ _/_ < _)
    rw [le_div_iff₀ hw, div_lt_iff₀ hw]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  refine ⟨⟨⌊t⌋₊, (Nat.floor_lt ht).2 ht'⟩,
    (criterion _).2 ⟨Nat.floor_le ht, Nat.lt_floor_add_one _⟩, ?_⟩
  intro r hr
  apply Fin.ext
  exact ((Nat.floor_eq_iff ht).2 ((criterion r).mp hr)).symm

/-- Full elementary partition theorem, not a hypothesis of the tower. -/
theorem tower_partition (g : CellLayout) (n : ℕ) :
    (∀ i, 0 ≤ (towerCell g n i).left ∧ (towerCell g n i).left < (towerCell g n i).right ∧
      (towerCell g n i).right ≤ towerCut n) ∧
    ∀ x : ℝ, 0 ≤ x → x < towerCut n → ∃! i, cellInside (towerCell g n i) x := by
  induction n with
  | zero =>
    constructor
    · intro i; norm_num [towerCell, towerCut]
    · intro x hx hy
      let i : Fin (g.d 0) := ⟨0, by rw [g.d_zero]; decide⟩
      refine ⟨i, ?_, ?_⟩
      · exact ⟨hx, by norm_num [towerCut] at hy; exact hy⟩
      · intro j _; apply Fin.ext; have hj := j.isLt; have hh := g.d_zero; change j.val = 0; omega
  | succ n ih =>
    let e := g.slots n
    constructor
    · intro i
      obtain ⟨s,rfl⟩ := e.surjective i
      rcases s with ⟨j,b⟩ | r
      · change 0 ≤ (towerCell g (n+1) (g.slots n (.inl (j,b)))).left ∧ _
        rw [towerCell_old]
        obtain ⟨h₁,h₂,h₃⟩ := ih.1 j
        have h₄ := towerCut_lt n
        cases b <;> simp only [Cell.half, Bool.false_eq_true, ite_false, ite_true] <;>
          exact ⟨by linarith, by linarith, by linarith⟩
      · rw [show e (.inr r) = g.slots n (.inr r) by rfl, towerCell_fresh]
        obtain ⟨h₁,h₂,h₃⟩ := towerFresh_bounds g n r
        exact ⟨(towerCut_bounds n).1.trans h₁,h₂,h₃⟩
    · intro x hx hy
      apply e.existsUnique_congr_right.mp
      by_cases h : x < towerCut n
      · obtain ⟨i,hi,huni⟩ := ih.2 x hx h
        obtain ⟨b,hb,hunb⟩ := half_unique_inside _ hi
        refine ⟨.inl (i,b), by simpa [e] using hb, ?_⟩
        rintro (⟨j,c⟩ | r) hr
        · have hc : cellInside ((towerCell g n j).half c) x := by simpa [e] using hr
          have hj := huni j (half_subset_inside _ _ hc (ih.1 j).2.1)
          subst j
          rw [hunb c hc]
        · have hf : cellInside (towerFresh g n r) x := by simpa [e] using hr
          exact False.elim ((not_le.mpr h) ((towerFresh_bounds g n r).1.trans hf.1))
      · obtain ⟨r,hr,hun⟩ := towerFresh_unique g n x (le_of_not_gt h) hy
        refine ⟨.inr r, by simpa [e] using hr, ?_⟩
        rintro (⟨i,b⟩ | s) hs
        · have hb : cellInside ((towerCell g n i).half b) x := by simpa [e] using hs
          exact False.elim (h ((half_subset_inside _ _ hb (ih.1 i).2.1).2.trans_le (ih.1 i).2.2))
        · have hf : cellInside (towerFresh g n s) x := by simpa [e] using hs
          exact congrArg Sum.inr (hun s hf)

theorem towerCells_spec (g : CellLayout) (n : ℕ) :
    (∀ i, 0 ≤ (towerCell g n i).left ∧ (towerCell g n i).left < (towerCell g n i).right ∧
      (towerCell g n i).right ≤ 1) ∧
    (∀ i j, i ≠ j → Disjoint (towerCell g n i).carrier (towerCell g n j).carrier) ∧
    (⋃ i, (towerCell g n i).carrier) = Subtype.val ⁻¹' Set.Ico 0 (towerCut n) := by
  obtain ⟨hb, hu⟩ := tower_partition g n
  refine ⟨fun i => ⟨(hb i).1,(hb i).2.1,(hb i).2.2.trans (towerCut_bounds n).2.le⟩, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hi hj
    exact hij ((hu x x.2.1 (hi.2.trans_le (hb i).2.2)).unique hi hj)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_Ico]
    exact ⟨fun ⟨i,hi⟩ => ⟨x.2.1,hi.2.trans_le (hb i).2.2⟩,
      fun h => (hu x h.1 h.2).exists⟩

theorem towerCell_volume (g : CellLayout) (n : ℕ) (i : Fin (g.d n)) :
    lebesgue.real (towerCell g n i).carrier = (towerCell g n i).length := by
  obtain ⟨hl,hm,hr⟩ := (towerCells_spec g n).1 i
  let a : unitInterval := ⟨(towerCell g n i).left,hl,hm.le.trans hr⟩
  let b : unitInterval := ⟨(towerCell g n i).right,hl.trans hm.le,hr⟩
  change (volume (Set.Ico a b)).toReal = (towerCell g n i).length
  rw [unitInterval.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hm.le)]
  rfl

theorem towerCell_length_pos (g : CellLayout) (n : ℕ) (i : Fin (g.d n)) :
    0 < (towerCell g n i).length := sub_pos.mpr ((towerCells_spec g n).1 i).2.1

theorem half_length (c : Cell) (b : Bool) : (c.half b).length = c.length / 2 := by
  cases b <;> simp [Cell.half,Cell.length] <;> ring

theorem towerCell_mesh (g : CellLayout) (n : ℕ) (i : Fin (g.d n)) :
    (towerCell g n i).length ≤ (1/2 : ℝ) ^ (n+1) := by
  induction n with
  | zero => norm_num [towerCell,Cell.length]
  | succ n ih =>
    obtain ⟨s,rfl⟩ := (g.slots n).surjective i
    rcases s with ⟨j,b⟩ | r
    · rw [towerCell_old, half_length, pow_succ]
      linarith [ih j]
    · rw [towerCell_fresh]
      have hw : (towerFresh g n r).length = towerWidth g n := by simp [towerFresh,Cell.length]; ring
      rw [hw, towerWidth, towerCut_step]
      have hn : (1 : ℝ) ≤ g.extra n := by exact_mod_cast g.extra_pos n
      exact div_le_self (by positivity) hn

theorem towerCells_exhaust (g : CellLayout) :
    ∀ᵐ x ∂lebesgue, ∃ n i, x ∈ (towerCell g n i).carrier := by
  filter_upwards [lebesgue.ae_ne (1 : unitInterval)] with x hx
  have hx' : (x:ℝ)<1 := lt_of_le_of_ne x.2.2 (fun h => hx (Subtype.ext h))
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hx') (by norm_num : (1/2:ℝ)<1)
  have hpow : (1/2:ℝ)^(k+1) ≤ (1/2:ℝ)^k := by rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0:ℝ)≤1/2) k]
  have h : x ∈ ⋃ i, (towerCell g k i).carrier := by
    rw [(towerCells_spec g k).2.2]
    exact ⟨x.2.1,by dsimp [towerCut]; linarith⟩
  exact ⟨k,Set.mem_iUnion.mp h⟩

/-- Raw (unnormalized) indicators at ALL exponents, including infinity. -/
def rawIndicator (p : Exponent) (c : Cell) : L p :=
  indicatorConstLp p.val (measurableSet_Ico.preimage measurable_subtype_coe)
    (measure_ne_top lebesgue c.carrier) (1 : ℂ)

theorem rawIndicator_ae (p : Exponent) (c : Cell) :
    ⇑(rawIndicator p c) =ᵐ[lebesgue] c.carrier.indicator (fun _ => (1:ℂ)) :=
  indicatorConstLp_coeFn

theorem rawIndicator_compatible (p q : Exponent) (c : Cell) :
    ⇑(rawIndicator p c) =ᵐ[lebesgue] ⇑(rawIndicator q c) :=
  (rawIndicator_ae p c).trans (rawIndicator_ae q c).symm

theorem rawIndicator_half (p : Exponent) (c : Cell) (hc : 0 < c.length) :
    rawIndicator p c = rawIndicator p (c.half false) + rawIndicator p (c.half true) := by
  apply Lp.ext
  filter_upwards [rawIndicator_ae p c,rawIndicator_ae p (c.half false),
    rawIndicator_ae p (c.half true), Lp.coeFn_add (rawIndicator p (c.half false))
      (rawIndicator p (c.half true))] with x h h₁ h₂ h₃
  rw [h,h₃,Pi.add_apply,h₁,h₂]
  by_cases hleft : (x:ℝ)<(c.left+c.right)/2
  · by_cases ha : c.left ≤ (x:ℝ)
    · have hr : (x:ℝ)<c.right := by dsimp [Cell.length] at hc; linarith
      simp [Cell.carrier,Cell.half,ha,hleft,hr,hleft.not_ge]
    · simp [Cell.carrier,Cell.half,ha,hleft.not_ge]
  · by_cases hb : (x:ℝ)<c.right
    · have ha : c.left≤(x:ℝ) := by dsimp [Cell.length] at hc; linarith
      simp [Cell.carrier,Cell.half,ha,hleft,le_of_not_gt hleft,hb]
    · simp [Cell.carrier,Cell.half,hb,hleft]

def rawRealize (g : CellLayout) (p : Exponent) (n : ℕ) (v : Fin (g.d n) → ℂ) : L p :=
  ∑ i, v i • rawIndicator p (towerCell g n i)

theorem rawRealize_ae (g : CellLayout) (p : Exponent) (n : ℕ) (v : Fin (g.d n) → ℂ) :
    ∀ᵐ x ∂lebesgue, rawRealize g p n v x = ∑ i, v i * (towerCell g n i).carrier.indicator
      (fun _ => (1:ℂ)) x := by
  unfold rawRealize
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => v i • rawIndicator p (towerCell g n i)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (v i) (rawIndicator p (towerCell g n i))),
    ae_all_iff.mpr (fun i => rawIndicator_ae p (towerCell g n i))] with x h hsm hc
  rw [h]
  exact Finset.sum_congr rfl (fun i _ => by rw [hsm i,Pi.smul_apply,hc i,smul_eq_mul])

theorem rawRealize_compatible (g : CellLayout) (p q : Exponent) (n : ℕ) (v : Fin (g.d n) → ℂ) :
    ⇑(rawRealize g p n v) =ᵐ[lebesgue] ⇑(rawRealize g q n v) := by
  filter_upwards [rawRealize_ae g p n v,rawRealize_ae g q n v] with x hp hq
  exact hp.trans hq.symm

def rawInclusion (g : CellLayout) (n : ℕ) (v : Fin (g.d n) → ℂ) : Fin (g.d (n+1)) → ℂ :=
  fun j => duplicateVector (κ := Fin (g.extra n)) v ((g.slots n).symm j)

theorem rawRealize_inclusion (g : CellLayout) (p : Exponent) (n : ℕ) (v : Fin (g.d n) → ℂ) :
    rawRealize g p (n+1) (rawInclusion g n v) = rawRealize g p n v := by
  classical
  unfold rawRealize
  rw [← (g.slots n).sum_comp]
  simp only [rawInclusion,Equiv.symm_apply_apply,Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_bool,duplicateVector,towerCell_old,zero_smul,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_add, add_comm, ← rawIndicator_half p (towerCell g n i) (towerCell_length_pos g n i)]

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: TowerExtension.lean -/

/-! Dense graph extension over arbitrary complex Banach spaces. This ports
`exists_unique_extension` from the old L2 Limit.lean without any orthogonality
assumption. It is meant for finite p, never for norm-density in L∞. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace PositiveInvariantSubspace.LJW

section DenseGraph
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- Restriction to a specified increasing family of actual subspaces. -/
structure DenseLinearTower (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  space : ℕ → Submodule ℂ E
  mono : Monotone space
  dense : Dense (⋃ n, (space n : Set E))

structure CoherentAction (V : DenseLinearTower E) (M : ℝ) where
  map : (n : ℕ) → V.space n →ₗ[ℂ] E
  bound : ∀ n (x : V.space n), ‖map n x‖ ≤ M * ‖(x : E)‖
  coherent : ∀ n (x : V.space n),
    map (n+1) ⟨x.val, V.mono (Nat.le_succ n) x.property⟩ = map n x

def graphAt {V : DenseLinearTower E} {M : ℝ} (A : CoherentAction V M) (n : ℕ) :
    Submodule ℂ (E × E) :=
  LinearMap.range ((V.space n).subtype.prod (A.map n))

theorem graphAt_mono {V : DenseLinearTower E} {M : ℝ} (A : CoherentAction V M) :
    Monotone (graphAt A) := by
  apply monotone_nat_of_le_succ
  intro n z hz
  obtain ⟨x,rfl⟩ := hz
  exact ⟨⟨x.val,V.mono (Nat.le_succ n) x.property⟩,
    Prod.ext rfl (A.coherent n x)⟩

def ExtendsAction {V : DenseLinearTower E} {M : ℝ} (A : CoherentAction V M)
    (B : E →L[ℂ] E) : Prop := ∀ n (x : V.space n), B x.val = A.map n x

/-- The full bounded extension exists on E, with the original bound M.
No finite-rank norm limit is used: each lift acts on all later copies. -/
theorem exists_extension {V : DenseLinearTower E} {M : ℝ} (A : CoherentAction V M)
    (hM : 0 ≤ M) : ∃ B : E →L[ℂ] E, ExtendsAction A B ∧ ‖B‖ ≤ M := by
  let G := ⨆ n, graphAt A n
  let e := (LinearMap.fst ℂ E E).comp G.subtype
  let f := (LinearMap.snd ℂ E E).comp G.subtype
  have point (n : ℕ) (x : V.space n) : (x.val,A.map n x) ∈ G :=
    le_iSup (graphAt A) n (show _ ∈ graphAt A n from ⟨x,rfl⟩)
  have he : DenseRange e := by
    apply V.dense.mono
    intro x hx
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨_,point n ⟨x,hn⟩⟩,rfl⟩
  have hb (z : G) : ‖f z‖ ≤ M * ‖e z‖ := by
    obtain ⟨n,x,hx⟩ := (Submodule.mem_iSup_of_directed _ (graphAt_mono A).directed_le).mp z.property
    change ‖z.val.2‖ ≤ M * ‖z.val.1‖
    rw [← hx]
    exact A.bound n x
  let B := f.extendOfNorm e
  have act : ExtendsAction A B := fun n x =>
    LinearMap.extendOfNorm_eq he ⟨M,hb⟩ (⟨_,point n x⟩ : G)
  refine ⟨B,act,ContinuousLinearMap.opNorm_le_bound _ hM ?_⟩
  apply V.dense.induction (P := fun x => ‖B x‖ ≤ M * ‖x‖) _
    (isClosed_le (by fun_prop) (by fun_prop))
  intro x hx
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
  rw [show B x = A.map n ⟨x,hn⟩ from act n ⟨x,hn⟩]
  exact A.bound n ⟨x,hn⟩

theorem extension_unique {V : DenseLinearTower E} {M : ℝ} (A : CoherentAction V M)
    (B C : E →L[ℂ] E) (hB : ExtendsAction A B) (hC : ExtendsAction A C) : B = C := by
  ext x
  apply V.dense.induction (P := fun x => B x = C x) _
    (isClosed_eq B.continuous C.continuous)
  intro y hy
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hy
  exact (hB n ⟨y,hn⟩).trans (hC n ⟨y,hn⟩).symm

/-- Norm convergence preserves any common-space compatibility expressed by
bounded embeddings. The application uses the actual inclusions into L1. -/
theorem compatible_limits {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (i : E →L[ℂ] G) (j : F →L[ℂ] G)
    (A : ℕ → E →L[ℂ] E) (B : ℕ → F →L[ℂ] F)
    (Al : E →L[ℂ] E) (Bl : F →L[ℂ] F)
    (ha : Tendsto A atTop (𝓝 Al)) (hb : Tendsto B atTop (𝓝 Bl))
    (x : E) (y : F) (h : ∀ n, i (A n x) = j (B n y)) : i (Al x) = j (Bl y) := by
  have ha' : Tendsto (fun n => i (A n x)) atTop (𝓝 (i (Al x))) :=
    ((show Continuous (fun T : E →L[ℂ] E => i (T x)) by fun_prop).continuousAt.tendsto.comp ha)
  have hb' : Tendsto (fun n => j (B n y)) atTop (𝓝 (j (Bl y))) :=
    ((show Continuous (fun T : F →L[ℂ] F => j (T y)) by fun_prop).continuousAt.tendsto.comp hb)
  have he : (fun n => i (A n x)) = (fun n => j (B n y)) := funext h
  rw [he] at ha'
  exact tendsto_nhds_unique ha' hb'

end DenseGraph

section Patching
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "End" => E →L[ℂ] E

/-- Explicit accumulation of splitting errors through an arbitrary number
of stages. At each stage the disjoint-block embedding is contractive;
the error is never multiplied by the number of descendants. -/
theorem patch_error_induction (ideal : ℕ → Set End) (target : ℕ → End)
    (lift : ℕ → End → End) (γ : ℕ → ℝ)
    (hLift : ∀ n A B, ‖lift n A - lift n B‖ ≤ ‖A-B‖)
    (hTarget : ∀ n, lift n (target n) = target (n+1))
    (hStep : ∀ n A, A ∈ ideal n → ∃ B ∈ ideal (n+1), ‖B-lift n A‖ ≤ γ n)
    (hbase : target 0 ∈ ideal 0) (n : ℕ) :
    ∃ A ∈ ideal n, ‖A-target n‖ ≤ ∑ j ∈ Finset.range n, γ j := by
  induction n with
  | zero => exact ⟨target 0,hbase,by simp⟩
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih
    obtain ⟨B,hB,hb⟩ := hStep n A hA
    refine ⟨B,hB,?_⟩
    rw [← hTarget n,Finset.sum_range_succ]
    calc
      _ = ‖(B-lift n A)+(lift n A-lift n (target n))‖ := by congr 1; abel
      _ ≤ ‖B-lift n A‖+‖lift n A-lift n (target n)‖ := norm_add_le _ _
      _ ≤ γ n + ‖A-target n‖ := add_le_add hb (hLift n A (target n))
      _ ≤ _ := by linarith

end Patching
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: PhaseTest.lean -/

/-! Direct finite dual test. No identification of the continuous dual of Lp
is used. The support inequality follows from domination by a genuine
Lebesgue indicator, and applies at p=1. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace PositiveInvariantSubspace.LJW

/-- Unit phase of the conjugate of z (zero at z=0). -/
def matchingPhase (z : ℂ) : ℂ := if z=0 then 0 else star z / (‖z‖ : ℂ)

theorem matchingPhase_norm (z : ℂ) : ‖matchingPhase z‖ ≤ 1 := by
  by_cases hz : z=0
  · simp [matchingPhase,hz]
  · rw [matchingPhase,if_neg hz,norm_div,norm_star,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]

theorem matchingPhase_mul (z : ℂ) : matchingPhase z*z = (‖z‖ : ℂ) := by
  by_cases hz : z=0
  · simp [hz,matchingPhase]
  · rw [matchingPhase,if_neg hz]
    have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    calc
      _ = (z * star z) / (‖z‖ : ℂ) := by ring
      _ = ((‖z‖ : ℂ)^2) / (‖z‖ : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      _ = _ := by field_simp [hn]

/-- The actual bounded phase-matched step vector on a selected set of cells. -/
def phaseTest (g : CellLayout) (p : Exponent) (n : ℕ)
    (J : Finset (Fin (g.d n))) (φ : L p →L[ℂ] ℂ) : L p :=
  ∑ i ∈ J, matchingPhase (φ (rawIndicator p (towerCell g n i))) •
    rawIndicator p (towerCell g n i)

theorem phaseTest_value (g : CellLayout) (p : Exponent) (n : ℕ)
    (J : Finset (Fin (g.d n))) (φ : L p →L[ℂ] ℂ) :
    φ (phaseTest g p n J φ) = ((∑ i ∈ J, ‖φ (rawIndicator p (towerCell g n i))‖ : ℝ) : ℂ) := by
  simp only [phaseTest,map_sum,map_smul,smul_eq_mul,matchingPhase_mul,Complex.ofReal_sum]

def selectedCells (g : CellLayout) (n : ℕ) (J : Finset (Fin (g.d n))) : Set unitInterval :=
  ⋃ i ∈ J, (towerCell g n i).carrier

theorem selectedCells_measurable (g : CellLayout) (n : ℕ) (J : Finset (Fin (g.d n))) :
    MeasurableSet (selectedCells g n J) := by
  unfold selectedCells
  exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ => measurableSet_Ico.preimage measurable_subtype_coe))

def selectedIndicator (g : CellLayout) (p : Exponent) (n : ℕ) (J : Finset (Fin (g.d n))) : L p :=
  indicatorConstLp p.val (selectedCells_measurable g n J)
    (measure_ne_top lebesgue _) (1 : ℂ)

/-- Pointwise domination by the union indicator, using disjointness of actual
cells. The norm monotonicity lemma works for all exponents. -/
theorem phaseTest_norm (g : CellLayout) (p : Exponent) (n : ℕ)
    (J : Finset (Fin (g.d n))) (φ : L p →L[ℂ] ℂ) :
    ‖phaseTest g p n J φ‖ ≤ ‖selectedIndicator g p n J‖ := by
  classical
  apply Lp.norm_le_norm_of_ae_le
  unfold phaseTest selectedIndicator
  filter_upwards [Lp.coeFn_fun_finsetSum J (fun i => matchingPhase (φ (rawIndicator p (towerCell g n i))) • rawIndicator p (towerCell g n i)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (matchingPhase (φ (rawIndicator p (towerCell g n i)))) (rawIndicator p (towerCell g n i))),
    ae_all_iff.mpr (fun i => rawIndicator_ae p (towerCell g n i)),
    (indicatorConstLp_coeFn (p := p.val) (hs := selectedCells_measurable g n J)
      (hμs := measure_ne_top lebesgue (selectedCells g n J)) (c := (1:ℂ)))] with x hs hsm hi hJ
  rw [hs,hJ]
  by_cases hx : x ∈ selectedCells g n J
  · obtain ⟨i,hiJ,hxi⟩ : ∃ i ∈ J, x ∈ (towerCell g n i).carrier := by simpa [selectedCells] using hx
    rw [Set.indicator_of_mem hx,Finset.sum_eq_single i]
    · rw [hsm i,Pi.smul_apply,hi i,Set.indicator_of_mem hxi,smul_eq_mul,mul_one,norm_one]
      exact matchingPhase_norm _
    · intro j hj hji
      have hxj : x ∉ (towerCell g n j).carrier := fun hxj =>
        Set.disjoint_left.mp ((towerCells_spec g n).2.1 i j hji.symm) hxi hxj
      rw [hsm j,Pi.smul_apply,hi j,Set.indicator_of_notMem hxj,smul_zero]
    · exact fun h => (h hiJ).elim
  · rw [Set.indicator_of_notMem hx]
    have hzero : (∑ i ∈ J, (matchingPhase (φ (rawIndicator p (towerCell g n i))) • rawIndicator p (towerCell g n i)) x) = 0 := by
      apply Finset.sum_eq_zero
      intro i hiJ
      have hxi : x ∉ (towerCell g n i).carrier := fun hh => hx (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hiJ,hh⟩⟩)
      rw [hsm i,Pi.smul_apply,hi i,Set.indicator_of_notMem hxi,smul_zero]
    simp only [hzero, le_refl]

/-- The actual support-control estimate underlying the direct-dual tail.
The right side is the norm of the selected union indicator. For finite p,
`norm_indicatorConstLp` converts it to measure^(1/p). -/
theorem dual_selected_mass (g : CellLayout) (p : Exponent) (n : ℕ)
    (J : Finset (Fin (g.d n))) (φ : L p →L[ℂ] ℂ) (hφ : ‖φ‖≤1) :
    (∑ i ∈ J, ‖φ (rawIndicator p (towerCell g n i))‖) ≤ ‖selectedIndicator g p n J‖ := by
  have hpos : 0≤∑ i ∈ J, ‖φ (rawIndicator p (towerCell g n i))‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  calc
    _ = ‖φ (phaseTest g p n J φ)‖ := by
      rw [phaseTest_value,Complex.norm_real,Real.norm_of_nonneg hpos]
    _ ≤ ‖φ‖ * ‖phaseTest g p n J φ‖ := φ.le_opNorm _
    _ ≤ ‖phaseTest g p n J φ‖ := mul_le_of_le_one_left (norm_nonneg _) hφ
    _ ≤ _ := phaseTest_norm g p n J φ

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: BinaryPatch.lean -/

/-! Full branching, unlike repeating the same element in all copies. Each leaf
may carry a different ideal element, chosen using that copy's test pair. -/
noncomputable section
open scoped BigOperators
namespace PositiveInvariantSubspace.LJW

section Branches
variable {X : ℕ → Type*}

inductive PatchTree (I : (n : ℕ) → Set (X n)) (base : ℕ) : ℕ → Type _
  | leaf (a : X base) (ha : a ∈ I base) : PatchTree I base 0
  | fork {n : ℕ} (left right : PatchTree I base n) : PatchTree I base (n+1)

def patchTarget {I : (n : ℕ) → Set (X n)} {base : ℕ}
    (dup : (n : ℕ) → X n → X n → X (n+1)) :
    {h : ℕ} → PatchTree I base h → X (base+h)
  | _, .leaf a _ => a
  | n+1, .fork left right => dup (base+n) (patchTarget dup left) (patchTarget dup right)

/-- Error calculus for arbitrary dependent finite matrix sizes. The real
instance uses weighted endpoint bounds on A-B. No vector cyclicity occurs in
these assumptions. They are verified by duplicate_bound and the triangle
inequality for the weighted row/column sums. -/
theorem patchTree_exists {I : (n : ℕ) → Set (X n)} {base : ℕ}
    (dup : (n : ℕ) → X n → X n → X (n+1))
    (Err : (n : ℕ) → X n → X n → ℝ → Prop) (γ : ℕ → ℝ)
    (hzero : ∀ n a, Err n a a 0)
    (htri : ∀ n a b c e f, Err n a b e → Err n b c f → Err n a c (e+f))
    (hdup : ∀ n a b c d e, Err n a c e → Err n b d e →
      Err (n+1) (dup n a b) (dup n c d) e)
    (hstep : ∀ n a b, a∈I n → b∈I n →
      ∃ c∈I (n+1), Err (n+1) c (dup n a b) (γ n))
    {h : ℕ} (T : PatchTree I base h) :
    ∃ a∈I (base+h), Err (base+h) a (patchTarget dup T)
      (∑ j ∈ Finset.range h, γ (base+j)) := by
  induction T with
  | leaf a ha => exact ⟨a,ha,by simpa [patchTarget] using hzero base a⟩
  | @fork n l r ihl ihr =>
    obtain ⟨a,ha,he⟩ := ihl
    obtain ⟨b,hb,hf⟩ := ihr
    obtain ⟨c,hc,hc'⟩ := hstep (base+n) a b ha hb
    have hd := hdup (base+n) a b (patchTarget dup l) (patchTarget dup r)
      (∑ j ∈ Finset.range n, γ (base+j)) he hf
    refine ⟨c,hc,?_⟩
    simpa only [patchTarget,Finset.sum_range_succ,add_comm (γ (base+n))] using!
      htri (base+n+1) c (dup (base+n) a b)
        (dup (base+n) (patchTarget dup l) (patchTarget dup r)) _ _ hc' hd

end Branches

section MatrixError
variable {ι : Type*} [Fintype ι]

theorem endpoint_add (w : ι → ℝ) (hw : ∀ i, 0≤w i)
    (A B : Matrix ι ι ℂ) (a b : ℝ)
    (hA : EndpointBound w A a) (hB : EndpointBound w B b) :
    EndpointBound w (A+B) (a+b) := by
  refine ⟨add_nonneg hA.1 hB.1, ?_, ?_⟩
  · intro i
    calc
      _ ≤ ∑ j, (‖A i j‖+‖B i j‖) := Finset.sum_le_sum (fun j _ => norm_add_le _ _)
      _ = _ + _ := Finset.sum_add_distrib
      _ ≤ _ := add_le_add (hA.2.1 i) (hB.2.1 i)
  · intro j
    calc
      _ ≤ ∑ i, w i * (‖A i j‖+‖B i j‖) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw i))
      _ = (∑ i, w i*‖A i j‖)+(∑ i, w i*‖B i j‖) := by simp only [mul_add,Finset.sum_add_distrib]
      _ ≤ a*w j+b*w j := add_le_add (hA.2.2 j) (hB.2.2 j)
      _ = _ := by ring

theorem endpoint_triangle (w : ι → ℝ) (hw : ∀ i, 0≤w i)
    (A B C : Matrix ι ι ℂ) (a b : ℝ)
    (hA : EndpointBound w (A-B) a) (hB : EndpointBound w (B-C) b) :
    EndpointBound w (A-C) (a+b) := by
  have h := endpoint_add w hw (A-B) (B-C) a b hA hB
  rw [show A-B+(B-C)=A-C by abel] at h
  exact h

variable {κ : Type*} [Fintype κ]

theorem duplicate_diff (A B C D : Matrix ι ι ℂ) :
    duplicateMatrix (κ := κ) A B - duplicateMatrix C D = duplicateMatrix (A-C) (B-D) := by
  ext i j
  rcases i with ⟨i,s⟩ | i <;> rcases j with ⟨j,t⟩ | j <;> try simp [duplicateMatrix]
  cases s <;> cases t <;> simp [duplicateMatrix]

theorem duplicate_error (w : ι → ℝ) (fresh : κ → ℝ) (hf : ∀ i, 0≤fresh i)
    (A B C D : Matrix ι ι ℂ) (e : ℝ)
    (h₁ : EndpointBound w (A-C) e) (h₂ : EndpointBound w (B-D) e) :
    EndpointBound (duplicateWeight w fresh) (duplicateMatrix A B - duplicateMatrix C D) e := by
  rw [duplicate_diff]
  exact duplicate_bound w fresh (A-C) (B-D) e hf h₁ h₂

end MatrixError
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: RawTowerDensity.lean -/

/-! Actual finite-p density for the arbitrary cell tower. The proof adapts the
old Levels.levels_dense from normalized L2 to unnormalized indicators and
arbitrary finite p. It does not assert norm density at p = ∞.
New draft, not compiled. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal Topology
namespace PositiveInvariantSubspace.LJW

def rawLinear (g : CellLayout) (p : Exponent) (n : ℕ) :
    (Fin (g.d n) → ℂ) →ₗ[ℂ] L p where
  toFun := rawRealize g p n
  map_add' v u := by simp [rawRealize, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [rawRealize, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

theorem rawRealize_values (g : CellLayout) (p : Exponent) (n : ℕ) (v : Fin (g.d n) → ℂ) :
    ∀ᵐ x ∂lebesgue,
      (∀ i, x ∈ (towerCell g n i).carrier → rawRealize g p n v x = v i) ∧
      (x ∉ ⋃ i, (towerCell g n i).carrier → rawRealize g p n v x = 0) := by
  classical
  filter_upwards [rawRealize_ae g p n v] with x hx
  constructor
  · intro i hi
    rw [hx, Finset.sum_eq_single i]
    · simp [Set.indicator_of_mem hi]
    · intro j _ hj
      have hjx : x ∉ (towerCell g n j).carrier := fun h =>
        Set.disjoint_left.mp ((towerCells_spec g n).2.1 j i hj) h hi
      simp [Set.indicator_of_notMem hjx]
    · simp
  · intro h
    rw [hx]
    exact Finset.sum_eq_zero fun i _ => by
      have hi : x ∉ (towerCell g n i).carrier := fun hm => h (Set.mem_iUnion.mpr ⟨i,hm⟩)
      simp [Set.indicator_of_notMem hi]

/-- Injectivity is not assumed: every coordinate has positive measure. -/
theorem rawLinear_injective (g : CellLayout) (p : Exponent) (n : ℕ) :
    Function.Injective (rawLinear g p n) := by
  classical
  apply (LinearMap.ker_eq_bot).mp
  apply le_antisymm _ bot_le
  intro v hv
  have hv0 : rawRealize g p n v = 0 := hv
  have hvAE : ∀ᵐ x ∂lebesgue, rawRealize g p n v x = 0 := by
    rw [hv0]
    exact Lp.coeFn_zero ℂ p.val lebesgue
  change v = 0
  funext i
  by_contra hne
  have hempty : ∀ᵐ x ∂lebesgue, x ∉ (towerCell g n i).carrier := by
    filter_upwards [hvAE, rawRealize_values g p n v] with x h0 hval
    intro hi
    exact hne ((hval.1 i hi).symm.trans h0)
  have hmeasure : lebesgue (towerCell g n i).carrier = 0 := by
    simpa only [ae_iff, not_not] using! hempty
  have hvol := towerCell_volume g n i
  change (lebesgue (towerCell g n i).carrier).toReal = _ at hvol
  rw [hmeasure, ENNReal.toReal_zero] at hvol
  exact (towerCell_length_pos g n i).ne' hvol.symm

set_option maxHeartbeats 900000 in
/-- Every actual finite exponent has norm-dense raw steps, including p=1. -/
theorem rawLevels_dense (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) :
    Dense (⋃ n, Set.range (rawRealize g p n)) := by
  classical
  have hp0 : p.val ≠ 0 := by
    intro h
    have h' := p.property
    rw [h] at h'
    exact (not_le.mpr (zero_lt_one : (0 : ℝ≥0∞) < 1)) h'
  have hp1 : 1 ≤ p.val := p.property
  let U := ⋃ n, Set.range (rawRealize g p n)
  have hc : DenseRange (ContinuousMap.toLp (E := ℂ) p.val lebesgue ℂ) :=
    ContinuousMap.toLp_denseRange _ _ _ hp
  suffices sub : Set.range (ContinuousMap.toLp (E := ℂ) p.val lebesgue ℂ) ⊆ closure U from
    fun x => closure_minimal sub isClosed_closure (hc x)
  rintro _ ⟨f,rfl⟩
  let sample (n : ℕ) (i : Fin (g.d n)) : unitInterval :=
    ⟨(towerCell g n i).left, (towerCells_spec g n).1 i |>.1,
      ((towerCells_spec g n).1 i).2.1.le.trans ((towerCells_spec g n).1 i).2.2⟩
  let coeff (n : ℕ) (i : Fin (g.d n)) : ℂ := f (sample n i)
  let a (n : ℕ) : L p := rawRealize g p n (coeff n)
  let F : L p := ContinuousMap.toLp p.val lebesgue ℂ f
  have values (n : ℕ) : ∀ᵐ x ∂lebesgue,
      (∀ i, x ∈ (towerCell g n i).carrier → (a n) x = f (sample n i)) ∧
      (x ∉ ⋃ i, (towerCell g n i).carrier → (a n) x = 0) :=
    rawRealize_values g p n (coeff n)
  have bound (n : ℕ) : ∀ᵐ x ∂lebesgue, ‖(a n) x‖ ≤ ‖f‖ := by
    filter_upwards [values n] with x hx
    by_cases h : x ∈ ⋃ i, (towerCell g n i).carrier
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      rw [hx.1 i hi]
      exact f.norm_coe_le_norm _
    · rw [hx.2 h, norm_zero]
      exact norm_nonneg _
  have decay : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have shifted : Tendsto (fun n : ℕ => (1/2 : ℝ)^(n+1)) atTop (𝓝 0) :=
    decay.comp (tendsto_add_atTop_nat 1)
  have point : ∀ᵐ x ∂lebesgue, Tendsto (fun n => (a n) x) atTop (𝓝 (F x)) := by
    filter_upwards [ae_all_iff.mpr values, lebesgue.ae_ne (1 : unitInterval),
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := p.val) lebesgue f] with x hx hx₁ hF
    change F x = f x at hF
    rw [hF]
    have hlt : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 (fun h => hx₁ (Subtype.ext h))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hcont⟩ := Metric.continuousAt_iff.mp f.continuous.continuousAt ε hε
    filter_upwards [shifted.eventually_lt_const hδ, shifted.eventually_lt_const (sub_pos.mpr hlt)] with n hmesh hsupport
    have hmem : x ∈ ⋃ i, (towerCell g n i).carrier := by
      rw [(towerCells_spec g n).2.2]
      exact ⟨x.2.1,by unfold towerCut; linarith⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hmem
    rw [(hx n).1 i hi]
    apply hcont
    change (towerCell g n i).left ≤ (x : ℝ) ∧ (x : ℝ) < (towerCell g n i).right at hi
    change dist (towerCell g n i).left (x : ℝ) < δ
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hi.1)]
    have hm := towerCell_mesh g n i
    dsimp [Cell.length] at hm
    linarith [hi.2]
  have hUI : UnifIntegrable (fun n => ⇑(a n)) p.val lebesgue := by
    have hconst : UnifIntegrable (fun (_ : ℕ) (_ : unitInterval) => (‖f‖ : ℂ)) p.val lebesgue :=
      unifIntegrable_const hp1 hp (memLp_const _)
    apply hconst.ae_mono (fun n => (Lp.stronglyMeasurable (a n)).aestronglyMeasurable)
    intro n
    filter_upwards [bound n] with x hx
    apply enorm_le_iff_norm_le.mpr
    simpa using hx
  have ht : Tendsto a atTop (𝓝 F) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    exact tendsto_Lp_finite_of_tendsto_ae_of_meas hp1 hp
      (fun n => Lp.stronglyMeasurable (a n)) (Lp.stronglyMeasurable F) (Lp.memLp F) hUI point
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => Set.mem_iUnion.mpr ⟨n,coeff n,rfl⟩)

/-- The actual increasing dense linear tower to which TowerExtension applies. -/
def rawDenseTower (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) : DenseLinearTower (L p) where
  space n := LinearMap.range (rawLinear g p n)
  mono := by
    apply monotone_nat_of_le_succ
    intro n x hx
    obtain ⟨v,rfl⟩ := hx
    exact ⟨rawInclusion g n v, rawRealize_inclusion g p n v⟩
  dense := rawLevels_dense g p hp

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: RawTowerNorm.lean -/

/-! Exact Lebesgue norms and pairings of the raw finite coordinates. These
identities concern actual Lp elements, not a hypothetical weighted norm on
an auxiliary finite space. The complement of the active cells contributes
zero. Source proof draft, not yet compiled. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators ENNReal Matrix ComplexOrder
namespace PositiveInvariantSubspace.LJW

def cellWeight (g : CellLayout) (n : ℕ) (i : Fin (g.d n)) : ℝ :=
  (towerCell g n i).length

theorem cellWeight_pos (g : CellLayout) (n : ℕ) (i : Fin (g.d n)) :
    0 < cellWeight g n i := towerCell_length_pos g n i

theorem cellWeight_measure (g : CellLayout) (n : ℕ) (i : Fin (g.d n)) :
    lebesgue.real (towerCell g n i).carrier = cellWeight g n i :=
  towerCell_volume g n i

theorem cellWeight_old (g : CellLayout) (n : ℕ) (i : Fin (g.d n)) (b : Bool) :
    cellWeight g (n+1) (g.slots n (.inl (i,b))) = cellWeight g n i / 2 := by
  simp only [cellWeight, towerCell_old, half_length]

theorem cell_measurable (g : CellLayout) (n : ℕ) (i : Fin (g.d n)) :
    MeasurableSet (towerCell g n i).carrier :=
  measurableSet_Ico.preimage measurable_subtype_coe

section Integration
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- An integral of a raw finite step, even with values in another Banach space. -/
theorem rawStep_integral (g : CellLayout) (n : ℕ) (a : Fin (g.d n) → E) :
    (∫ x, ∑ i, (towerCell g n i).carrier.indicator (fun _ => a i) x ∂lebesgue) =
      ∑ i, cellWeight g n i • a i := by
  classical
  rw [integral_finsetSum Finset.univ (fun i _ =>
    (integrable_const (a i)).indicator (cell_measurable g n i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator_const _ (cell_measurable g n i), cellWeight_measure]

/-- General pointwise substitution for any observable of a raw step that
vanishes at zero. Disjointness, not orthogonality, is the input. -/
theorem rawObservable_ae (g : CellLayout) (p : Exponent) (n : ℕ)
    (v : Fin (g.d n) → ℂ) (φ : ℂ → E) (hφ : φ 0 = 0) :
    ∀ᵐ x ∂lebesgue, φ (rawRealize g p n v x) =
      ∑ i, (towerCell g n i).carrier.indicator (fun _ => φ (v i)) x := by
  classical
  filter_upwards [rawRealize_values g p n v] with x hx
  by_cases h : x ∈ ⋃ i, (towerCell g n i).carrier
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    rw [hx.1 i hi, Finset.sum_eq_single i]
    · simp [Set.indicator_of_mem hi]
    · intro j _ hj
      have hnot : x ∉ (towerCell g n j).carrier := fun hmem =>
        Set.disjoint_left.mp ((towerCells_spec g n).2.1 j i hj) hmem hi
      simp [Set.indicator_of_notMem hnot]
    · simp
  · rw [hx.2 h, hφ]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hnot : x ∉ (towerCell g n i).carrier := fun hmem => h (Set.mem_iUnion.mpr ⟨i,hmem⟩)
    simp [Set.indicator_of_notMem hnot]

theorem rawObservable_integral (g : CellLayout) (p : Exponent) (n : ℕ)
    (v : Fin (g.d n) → ℂ) (φ : ℂ → E) (hφ : φ 0 = 0) :
    (∫ x, φ (rawRealize g p n v x) ∂lebesgue) =
      ∑ i, cellWeight g n i • φ (v i) := by
  rw [integral_congr_ae (rawObservable_ae g p n v φ hφ)]
  exact rawStep_integral g n (fun i => φ (v i))
end Integration

theorem exponent_ne_zero (p : Exponent) : p.val ≠ 0 := by
  intro h
  have hh := p.property
  rw [h] at hh
  norm_num at hh

theorem finiteExponent_ge_one (p : Exponent) (hp : p.val ≠ ⊤) : 1 ≤ p.val.toReal := by
  have h := ENNReal.toReal_mono hp p.property
  simpa using h

/-- The real p-th moment identity, for every finite real exponent p≥1. -/
theorem rawRealize_moment (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤)
    (n : ℕ) (v : Fin (g.d n) → ℂ) :
    (∫ x, ‖rawRealize g p n v x‖ ^ p.val.toReal ∂lebesgue) =
      ∑ i, cellWeight g n i * ‖v i‖ ^ p.val.toReal := by
  have hr := finiteExponent_ge_one p hp
  have h := rawObservable_integral g p n v (fun z : ℂ => ‖z‖ ^ p.val.toReal)
    (by rw [norm_zero, Real.zero_rpow (by linarith : p.val.toReal ≠ 0)])
  simpa only [smul_eq_mul] using h

/-- The actual Lp norm is the root of the weighted finite sum. -/
theorem rawRealize_norm (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤)
    (n : ℕ) (v : Fin (g.d n) → ℂ) :
    ‖rawRealize g p n v‖ =
      (∑ i, cellWeight g n i * ‖v i‖ ^ p.val.toReal) ^ p.val.toReal⁻¹ := by
  rw [Lp.norm_def, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (exponent_ne_zero p) hp
      (Lp.aestronglyMeasurable (rawRealize g p n v)), rawRealize_moment g p hp]

/-- A weighted Schur bound is now transferred to the actual Lp norm. -/
theorem rawRealize_matrix_bound (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤)
    (n : ℕ) (A : Matrix (Fin (g.d n)) (Fin (g.d n)) ℂ) (M : ℝ)
    (hA : EndpointBound (cellWeight g n) A M) (v : Fin (g.d n) → ℂ) :
    ‖rawRealize g p n (A *ᵥ v)‖ ≤ M * ‖rawRealize g p n v‖ := by
  let r := p.val.toReal
  have hr : 1 ≤ r := finiteExponent_ge_one p hp
  have hrp : 0 < r := by linarith
  have hpos (u : Fin (g.d n) → ℂ) : 0 ≤ ∑ i, cellWeight g n i * ‖u i‖ ^ r :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (cellWeight_pos g n i).le
      (Real.rpow_nonneg (norm_nonneg _) _))
  rw [rawRealize_norm g p hp, rawRealize_norm g p hp]
  change (∑ i, cellWeight g n i * ‖(A *ᵥ v) i‖ ^ r) ^ r⁻¹ ≤
    M * (∑ i, cellWeight g n i * ‖v i‖ ^ r) ^ r⁻¹
  calc
    _ ≤ (M ^ r * ∑ i, cellWeight g n i * ‖v i‖ ^ r) ^ r⁻¹ :=
      Real.rpow_le_rpow (hpos _) (endpoint_weighted_moment (cellWeight g n) A r M hr
        (fun i => (cellWeight_pos g n i).le) hA v) (inv_nonneg.mpr hrp.le)
    _ = _ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hA.1 _) (hpos v), ← Real.rpow_mul hA.1,
        mul_inv_cancel₀ hrp.ne', Real.rpow_one]

/-- Exact integral pairing of two actual raw step vectors, including when
one exponent is infinity. No duality representation theorem is needed. -/
theorem rawRealize_pairing (g : CellLayout) (p q : Exponent) (n : ℕ)
    (v u : Fin (g.d n) → ℂ) :
    pairing p q (rawRealize g p n v) (rawRealize g q n u) = rawPair (cellWeight g n) v u := by
  classical
  unfold pairing rawPair
  have he : ∀ᵐ x ∂lebesgue,
      rawRealize g p n v x * star (rawRealize g q n u x) =
        ∑ i, (towerCell g n i).carrier.indicator (fun _ => v i * star (u i)) x := by
    filter_upwards [rawRealize_values g p n v,rawRealize_values g q n u] with x hx hy
    by_cases h : x ∈ ⋃ i, (towerCell g n i).carrier
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
      rw [hx.1 i hi,hy.1 i hi,Finset.sum_eq_single i]
      · simp [Set.indicator_of_mem hi]
      · intro j _ hj
        have hnot : x ∉ (towerCell g n j).carrier := fun hmem =>
          Set.disjoint_left.mp ((towerCells_spec g n).2.1 j i hj) hmem hi
        simp [Set.indicator_of_notMem hnot]
      · simp
    · rw [hx.2 h,hy.2 h,zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hnot : x ∉ (towerCell g n i).carrier := fun hmem => h (Set.mem_iUnion.mpr ⟨i,hmem⟩)
      simp [Set.indicator_of_notMem hnot]
  rw [integral_congr_ae he, rawStep_integral]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.real_smul, mul_assoc]

/-- The actual integral adjoint identity on every finite level. -/
theorem rawRealize_adjoint (g : CellLayout) (p q : Exponent) (n : ℕ)
    (A : Matrix (Fin (g.d n)) (Fin (g.d n)) ℂ) (v u : Fin (g.d n) → ℂ) :
    pairing p q (rawRealize g p n (A *ᵥ v)) (rawRealize g q n u) =
    pairing p q (rawRealize g p n v) (rawRealize g q n (rawAdjoint (cellWeight g n) A *ᵥ u)) := by
  rw [rawRealize_pairing, rawRealize_pairing]
  exact rawAdjoint_pair (cellWeight g n) (cellWeight_pos g n) A v u

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: RawTowerLift.lean -/

/-! The actual repeated-copy extension on every finite Lebesgue Lp.
This adapts the verified L2 graph argument in Limit.lean, replacing Hilbert
isometries by the weighted Schur estimate. It is nonunital: the unused
reserve remains zero under the extension of the identity matrix.
New source, not yet compiled. -/
noncomputable section
open MeasureTheory Filter Polynomial
open scoped BigOperators Matrix Topology
namespace PositiveInvariantSubspace.LJW

abbrev RawMatrix (g : CellLayout) (n : ℕ) := Matrix (Fin (g.d n)) (Fin (g.d n)) ℂ
abbrev RawVec (g : CellLayout) (n : ℕ) := Fin (g.d n) → ℂ

/-- Transport the two identical disjoint copies to the chosen real cell
ordering. This is not the finite rank compression by raw averaging. -/
def rawAlpha (g : CellLayout) (n : ℕ) (A : RawMatrix g n) : RawMatrix g (n+1) :=
  fun i j => duplicateMatrix (κ := Fin (g.extra n)) A A
    ((g.slots n).symm i) ((g.slots n).symm j)

@[simp] theorem rawAlpha_slots (g : CellLayout) (n : ℕ) (A : RawMatrix g n)
    (i j : (Fin (g.d n) × Bool) ⊕ Fin (g.extra n)) :
    rawAlpha g n A (g.slots n i) (g.slots n j) = duplicateMatrix A A i j := by
  simp [rawAlpha]

@[simp] theorem cellWeight_slots (g : CellLayout) (n : ℕ)
    (i : (Fin (g.d n) × Bool) ⊕ Fin (g.extra n)) :
    cellWeight g (n+1) (g.slots n i) =
      duplicateWeight (cellWeight g n) (fun _ : Fin (g.extra n) => towerWidth g n) i := by
  rcases i with ⟨i,b⟩ | j
  · exact cellWeight_old g n i b
  · simp only [cellWeight, towerCell_fresh, duplicateWeight, towerFresh, Cell.length]
    ring

theorem rawAlpha_bound (g : CellLayout) (n : ℕ) (A : RawMatrix g n) (M : ℝ)
    (h : EndpointBound (cellWeight g n) A M) :
    EndpointBound (cellWeight g (n+1)) (rawAlpha g n A) M := by
  classical
  let f : Fin (g.extra n) → ℝ := fun _ => towerWidth g n
  have hd := duplicate_bound (cellWeight g n) f A A M
    (fun _ => (towerWidth_pos g n).le) h h
  refine ⟨h.1, ?_, ?_⟩
  · intro i
    obtain ⟨s,rfl⟩ := (g.slots n).surjective i
    rw [← (g.slots n).sum_comp (fun j => ‖rawAlpha g n A (g.slots n s) j‖)]
    simpa only [rawAlpha_slots] using hd.2.1 s
  · intro j
    obtain ⟨s,rfl⟩ := (g.slots n).surjective j
    rw [← (g.slots n).sum_comp (fun i => cellWeight g (n+1) i * ‖rawAlpha g n A i (g.slots n s)‖)]
    simpa only [cellWeight_slots, rawAlpha_slots, f] using hd.2.2 s

theorem rawAlpha_intertwine (g : CellLayout) (n : ℕ) (A : RawMatrix g n) (v : RawVec g n) :
    rawAlpha g n A *ᵥ rawInclusion g n v = rawInclusion g n (A *ᵥ v) := by
  classical
  funext i
  obtain ⟨s,rfl⟩ := (g.slots n).surjective i
  rw [Matrix.mulVec_apply_eq_sum, ← (g.slots n).sum_comp
    (fun j => rawAlpha g n A (g.slots n s) j * rawInclusion g n v j)]
  simp only [rawAlpha_slots, rawInclusion, Equiv.symm_apply_apply]
  exact congrFun (duplicate_intertwine (κ := Fin (g.extra n)) A v) s

/-- Multiplication really takes place on all later copies, including arbitrary
inputs on the reserve. The zero off-diagonal blocks are essential. -/
theorem rawAlpha_mul (g : CellLayout) (n : ℕ) (A B : RawMatrix g n) :
    rawAlpha g n (A * B) = rawAlpha g n A * rawAlpha g n B := by
  classical
  ext i j
  obtain ⟨s,rfl⟩ := (g.slots n).surjective i
  obtain ⟨t,rfl⟩ := (g.slots n).surjective j
  rw [Matrix.mul_apply, ← (g.slots n).sum_comp
    (fun k => rawAlpha g n A (g.slots n s) k * rawAlpha g n B k (g.slots n t))]
  simp only [rawAlpha_slots, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
  rcases s with ⟨i,a⟩ | i <;> rcases t with ⟨j,b⟩ | j
  · cases a <;> cases b <;> simp [duplicateMatrix, Matrix.mul_apply]
  · cases a <;> simp [duplicateMatrix]
  · cases b <;> simp [duplicateMatrix]
  · simp [duplicateMatrix]

theorem rawAlpha_add (g : CellLayout) (n : ℕ) (A B : RawMatrix g n) :
    rawAlpha g n (A+B) = rawAlpha g n A + rawAlpha g n B := by
  ext i j
  obtain ⟨s,rfl⟩ := (g.slots n).surjective i
  obtain ⟨t,rfl⟩ := (g.slots n).surjective j
  simp only [Matrix.add_apply, rawAlpha_slots]
  rcases s with ⟨i,a⟩ | i <;> rcases t with ⟨j,b⟩ | j
  · cases a <;> cases b <;> simp [duplicateMatrix]
  · simp [duplicateMatrix]
  · simp [duplicateMatrix]
  · simp [duplicateMatrix]

theorem rawAlpha_smul (g : CellLayout) (n : ℕ) (z : ℂ) (A : RawMatrix g n) :
    rawAlpha g n (z • A) = z • rawAlpha g n A := by
  ext i j
  obtain ⟨s,rfl⟩ := (g.slots n).surjective i
  obtain ⟨t,rfl⟩ := (g.slots n).surjective j
  simp only [Matrix.smul_apply, rawAlpha_slots]
  rcases s with ⟨i,a⟩ | i <;> rcases t with ⟨j,b⟩ | j
  · cases a <;> cases b <;> simp [duplicateMatrix]
  · simp [duplicateMatrix]
  · simp [duplicateMatrix]
  · simp [duplicateMatrix]

theorem rawAlpha_zero (g : CellLayout) (n : ℕ) : rawAlpha g n 0 = 0 := by
  simpa using rawAlpha_smul g n 0 0

/-- The weighted adjoint has the same replication rule since both cell
weights in a surviving block are halved by the same factor. -/
theorem rawAlpha_adjoint (g : CellLayout) (n : ℕ) (A : RawMatrix g n) :
    rawAdjoint (cellWeight g (n+1)) (rawAlpha g n A) =
      rawAlpha g n (rawAdjoint (cellWeight g n) A) := by
  ext i j
  obtain ⟨s,rfl⟩ := (g.slots n).surjective i
  obtain ⟨t,rfl⟩ := (g.slots n).surjective j
  change ((cellWeight g (n+1) (g.slots n t) / cellWeight g (n+1) (g.slots n s) : ℝ) : ℂ) *
    star (rawAlpha g n A (g.slots n t) (g.slots n s)) =
      rawAlpha g n (rawAdjoint (cellWeight g n) A) (g.slots n s) (g.slots n t)
  simp only [rawAlpha_slots, cellWeight_slots]
  rcases s with ⟨i,a⟩ | i <;> rcases t with ⟨j,b⟩ | j
  · have h : (cellWeight g n j / 2) / (cellWeight g n i / 2) =
        cellWeight g n j / cellWeight g n i := by
      field_simp [(cellWeight_pos g n i).ne']
    cases a <;> cases b <;> simp [duplicateMatrix, duplicateWeight, rawAdjoint, h]
  · simp [duplicateMatrix]
  · simp [duplicateMatrix]
  · simp [duplicateMatrix]

/-- Iterated copies at all levels at and above n. -/
def rawIter (g : CellLayout) (n : ℕ) (A : RawMatrix g n) : (k : ℕ) → RawMatrix g (n+k)
  | 0 => A
  | k+1 => rawAlpha g (n+k) (rawIter g n A k)

theorem rawIter_bound (g : CellLayout) (n : ℕ) (A : RawMatrix g n) (M : ℝ)
    (h : EndpointBound (cellWeight g n) A M) (k : ℕ) :
    EndpointBound (cellWeight g (n+k)) (rawIter g n A k) M := by
  induction k with
  | zero => exact h
  | succ k ih => exact rawAlpha_bound g (n+k) _ M ih

theorem rawIter_intertwine (g : CellLayout) (n k : ℕ) (A : RawMatrix g n)
    (v : RawVec g (n+k)) :
    rawIter g n A (k+1) *ᵥ rawInclusion g (n+k) v =
      rawInclusion g (n+k) (rawIter g n A k *ᵥ v) :=
  rawAlpha_intertwine g (n+k) _ v

theorem rawIter_add (g : CellLayout) (n : ℕ) (A B : RawMatrix g n) (k : ℕ) :
    rawIter g n (A+B) k = rawIter g n A k + rawIter g n B k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rawIter, ih, rawAlpha_add]

theorem rawIter_mul (g : CellLayout) (n : ℕ) (A B : RawMatrix g n) (k : ℕ) :
    rawIter g n (A*B) k = rawIter g n A k * rawIter g n B k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rawIter, ih, rawAlpha_mul]

theorem rawIter_smul (g : CellLayout) (n : ℕ) (z : ℂ) (A : RawMatrix g n) (k : ℕ) :
    rawIter g n (z • A) k = z • rawIter g n A k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rawIter, ih, rawAlpha_smul]

theorem rawIter_adjoint (g : CellLayout) (n : ℕ) (A : RawMatrix g n) (k : ℕ) :
    rawIter g n (rawAdjoint (cellWeight g n) A) k =
      rawAdjoint (cellWeight g (n+k)) (rawIter g n A k) := by
  induction k with
  | zero => rfl
  | succ k ih => 
    simp only [rawIter, ih]
    exact (rawAlpha_adjoint g (n+k) (rawIter g n A k)).symm

/-- A finite matrix always has some common endpoint bound, independently of
its positivity, triangularity or its role in a later construction. -/
theorem endpoint_exists (g : CellLayout) (n : ℕ) (A : RawMatrix g n) :
    ∃ M : ℝ, EndpointBound (cellWeight g n) A M := by
  classical
  let w := cellWeight g n
  let R : ℝ := ∑ i, ∑ j, ‖A i j‖
  let C : ℝ := ∑ j, (∑ i, w i * ‖A i j‖) / w j
  have hw : ∀ i, 0 < w i := cellWeight_pos g n
  have hrow (i : Fin (g.d n)) : 0 ≤ ∑ j, ‖A i j‖ := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hcol (j : Fin (g.d n)) : 0 ≤ (∑ i, w i * ‖A i j‖) / w j :=
    div_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (norm_nonneg _))) (hw j).le
  have hR : 0 ≤ R := Finset.sum_nonneg (fun i _ => hrow i)
  have hC : 0 ≤ C := Finset.sum_nonneg (fun j _ => hcol j)
  refine ⟨R+C, add_nonneg hR hC, ?_, ?_⟩
  · intro i
    have hi : (∑ j, ‖A i j‖) ≤ R :=
      Finset.single_le_sum (fun k _ => hrow k) (Finset.mem_univ i)
    linarith
  · intro j
    have hj : (∑ i, w i * ‖A i j‖) / w j ≤ C :=
      Finset.single_le_sum (fun k _ => hcol k) (Finset.mem_univ j)
    apply (div_le_iff₀ (hw j)).mp
    linarith

/-- Matrix multiplication viewed as a linear map, with raw values unchanged. -/
def rawMatLin (g : CellLayout) (n : ℕ) (A : RawMatrix g n) : RawVec g n →ₗ[ℂ] RawVec g n where
  toFun v := A *ᵥ v
  map_add' v u := by
    funext i
    simp [Matrix.mulVec_apply_eq_sum, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext i
    simp only [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem rawTail_dense (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ) :
    Dense (⋃ k, Set.range (rawRealize g p (n+k))) := by
  have mono : Monotone (fun k => Set.range (rawRealize g p k)) :=
    monotone_nat_of_le_succ (fun k _ ⟨v,hv⟩ => ⟨rawInclusion g k v,
      (rawRealize_inclusion g p k v).trans hv⟩)
  apply (rawLevels_dense g p hp).mono
  intro x hx
  obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨k, mono (Nat.le_add_left k n) hk⟩

def RawExtends (g : CellLayout) (p : Exponent) (n : ℕ) (A : RawMatrix g n)
    (B : Op ℂ (L p)) : Prop :=
  ∀ k (v : RawVec g (n+k)), B (rawRealize g p (n+k) v) =
    rawRealize g p (n+k) (rawIter g n A k *ᵥ v)

private def rawGraph (g : CellLayout) (p : Exponent) (n : ℕ) (A : RawMatrix g n) (k : ℕ) :
    Submodule ℂ (L p × L p) :=
  LinearMap.range ((rawLinear g p (n+k)).prod
    ((rawLinear g p (n+k)).comp (rawMatLin g (n+k) (rawIter g n A k))))

private theorem rawGraph_mono (g : CellLayout) (p : Exponent) (n : ℕ) (A : RawMatrix g n) :
    Monotone (rawGraph g p n A) := by
  apply monotone_nat_of_le_succ
  rintro k _ ⟨v,rfl⟩
  refine ⟨rawInclusion g (n+k) v, Prod.ext (rawRealize_inclusion g p (n+k) v) ?_⟩
  change rawRealize g p (n+k+1) (rawIter g n A (k+1) *ᵥ rawInclusion g (n+k) v) = _
  rw [rawIter_intertwine, rawRealize_inclusion]
  rfl

theorem rawExt_on_tail (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ)
    {B C : Op ℂ (L p)}
    (h : ∀ k (v : RawVec g (n+k)), B (rawRealize g p (n+k) v) = C (rawRealize g p (n+k) v)) : B = C := by
  ext x : 1
  apply (rawTail_dense g p hp n).induction (P := fun x => B x = C x) _
    (isClosed_eq B.continuous C.continuous)
  intro y hy
  obtain ⟨k,v,rfl⟩ := Set.mem_iUnion.mp hy
  exact h k v

/-- Actual existence of the repeated-copy bounded operator, for each finite p,
with the SAME endpoint bound as the matrix. The proof does not require an
operator at infinity or a pre-existing infinite compatible family. -/
theorem exists_rawExtension (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤)
    (n : ℕ) (A : RawMatrix g n) (M : ℝ) (hA : EndpointBound (cellWeight g n) A M) :
    ∃ B : Op ℂ (L p), RawExtends g p n A B ∧ ‖B‖ ≤ M := by
  let G := ⨆ k, rawGraph g p n A k
  let e := (LinearMap.fst ℂ (L p) (L p)).comp G.subtype
  let f := (LinearMap.snd ℂ (L p) (L p)).comp G.subtype
  have point (k : ℕ) (v : RawVec g (n+k)) :
      (rawRealize g p (n+k) v, rawRealize g p (n+k) (rawIter g n A k *ᵥ v)) ∈ G :=
    le_iSup (rawGraph g p n A) k (show _ ∈ rawGraph g p n A k from ⟨v,rfl⟩)
  have he : DenseRange e := by
    apply (rawTail_dense g p hp n).mono
    intro x hx
    obtain ⟨k,v,rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨_,point k v⟩,rfl⟩
  have hb (z : G) : ‖f z‖ ≤ M * ‖e z‖ := by
    obtain ⟨k,v,hv⟩ := (Submodule.mem_iSup_of_directed _ (rawGraph_mono g p n A).directed_le).mp z.property
    change ‖z.val.2‖ ≤ M * ‖z.val.1‖
    rw [← hv]
    exact rawRealize_matrix_bound g p hp (n+k) (rawIter g n A k) M (rawIter_bound g n A M hA k) v
  let B := f.extendOfNorm e
  have hB : RawExtends g p n A B := fun k v =>
    LinearMap.extendOfNorm_eq he ⟨M,hb⟩ (⟨_,point k v⟩ : G)
  refine ⟨B,hB,ContinuousLinearMap.opNorm_le_bound _ hA.1 ?_⟩
  apply (rawTail_dense g p hp n).induction (P := fun x => ‖B x‖ ≤ M * ‖x‖) _
    (isClosed_le (by fun_prop) (by fun_prop))
  intro x hx
  obtain ⟨k,v,rfl⟩ := Set.mem_iUnion.mp hx
  rw [hB k v]
  exact rawRealize_matrix_bound g p hp (n+k) (rawIter g n A k) M (rawIter_bound g n A M hA k) v

theorem exists_unique_rawExtension (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤)
    (n : ℕ) (A : RawMatrix g n) : ∃! B : Op ℂ (L p), RawExtends g p n A B := by
  obtain ⟨M,hM⟩ := endpoint_exists g n A
  obtain ⟨B,hB,_⟩ := exists_rawExtension g p hp n A M hM
  refine ⟨B,hB,?_⟩
  intro C hC
  exact rawExt_on_tail g p hp n (fun k v => (hC k v).trans (hB k v).symm)

/-- The extension is canonical; its definition does not depend on any selected
bound M, so all endpoint bounds remain valid simultaneously. -/
def rawHat (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ) (A : RawMatrix g n) : Op ℂ (L p) :=
  (exists_unique_rawExtension g p hp n A).choose

theorem rawHat_spec (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ) (A : RawMatrix g n) :
    RawExtends g p n A (rawHat g p hp n A) :=
  (exists_unique_rawExtension g p hp n A).choose_spec.1

theorem rawHat_bound (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ)
    (A : RawMatrix g n) (M : ℝ) (hA : EndpointBound (cellWeight g n) A M) :
    ‖rawHat g p hp n A‖ ≤ M := by
  obtain ⟨B,hB,hM⟩ := exists_rawExtension g p hp n A M hA
  have he : rawHat g p hp n A = B := rawExt_on_tail g p hp n
    (fun k v => (rawHat_spec g p hp n A k v).trans (hB k v).symm)
  rw [he]
  exact hM

private theorem rawIter_shift (g : CellLayout) (n : ℕ) (A : RawMatrix g n) (k : ℕ) :
    HEq (rawIter g n A (k+1)) (rawIter g (n+1) (rawAlpha g n A) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have step {i j : ℕ} (h : i=j) {B : RawMatrix g i} {C : RawMatrix g j} (hh : HEq B C) :
        HEq (rawAlpha g i B) (rawAlpha g j C) := by
      subst j
      cases hh
      rfl
    exact step (by omega : n+(k+1) = n+1+k) ih

theorem rawHat_shift (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ) (A : RawMatrix g n) :
    rawHat g p hp (n+1) (rawAlpha g n A) = rawHat g p hp n A := by
  have move {i j : ℕ} (h : i=j) {B : RawMatrix g i} {C : RawMatrix g j} (he : HEq B C)
      (hx : ∀ x : RawVec g i, rawHat g p hp n A (rawRealize g p i x) = rawRealize g p i (B *ᵥ x)) :
      ∀ x : RawVec g j, rawHat g p hp n A (rawRealize g p j x) = rawRealize g p j (C *ᵥ x) := by
    subst j
    cases he
    exact hx
  apply rawExt_on_tail g p hp (n+1)
  intro k v
  rw [rawHat_spec g p hp (n+1) _ k v]
  exact (move (by omega : n+(k+1) = n+1+k) (rawIter_shift g n A k)
    (rawHat_spec g p hp n A (k+1)) v).symm

theorem rawHat_add (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ) (A B : RawMatrix g n) :
    rawHat g p hp n (A+B) = rawHat g p hp n A + rawHat g p hp n B := by
  apply rawExt_on_tail g p hp n
  intro k v
  rw [ContinuousLinearMap.add_apply, rawHat_spec g p hp n (A+B) k v,
    rawHat_spec g p hp n A k v, rawHat_spec g p hp n B k v, rawIter_add]
  have h : (rawIter g n A k + rawIter g n B k) *ᵥ v =
      rawIter g n A k *ᵥ v + rawIter g n B k *ᵥ v := by
    funext i
    simp [Matrix.mulVec_apply_eq_sum, add_mul, Finset.sum_add_distrib]
  rw [h]
  exact (rawLinear g p (n+k)).map_add _ _

theorem rawHat_smul (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ) (z : ℂ) (A : RawMatrix g n) :
    rawHat g p hp n (z • A) = z • rawHat g p hp n A := by
  apply rawExt_on_tail g p hp n
  intro k v
  rw [ContinuousLinearMap.smul_apply, rawHat_spec g p hp n (z • A) k v,
    rawHat_spec g p hp n A k v, rawIter_smul]
  have h : (z • rawIter g n A k) *ᵥ v = z • (rawIter g n A k *ᵥ v) := by
    funext i
    simp [Matrix.mulVec_apply_eq_sum, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [h]
  exact (rawLinear g p (n+k)).map_smul z _

theorem rawHat_mul (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ) (A B : RawMatrix g n) :
    rawHat g p hp n (A*B) = rawHat g p hp n A * rawHat g p hp n B := by
  apply rawExt_on_tail g p hp n
  intro k v
  rw [mul_apply_eq_comp, rawHat_spec g p hp n (A*B) k v,
    rawHat_spec g p hp n B k v, rawHat_spec g p hp n A k _, rawIter_mul]
  congr 1
  funext i
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem rawHat_zero (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ) :
    rawHat g p hp n 0 = 0 := by
  simpa using rawHat_smul g p hp n 0 0

theorem rawHat_sub (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ) (A B : RawMatrix g n) :
    rawHat g p hp n (A-B) = rawHat g p hp n A - rawHat g p hp n B := by
  have hn := rawHat_smul g p hp n (-1) B
  simp only [neg_one_smul] at hn
  simpa only [sub_eq_add_neg, hn] using rawHat_add g p hp n A (-B)

/-- Positive powers commute with the extension. The zeroth power does NOT
commute in general; the extension is nonunital. -/
theorem rawHat_pow_succ (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ)
    (A : RawMatrix g n) (k : ℕ) :
    rawHat g p hp n (A^(k+1)) = rawHat g p hp n A ^ (k+1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ A (k+1), rawHat_mul, ih, pow_succ _ (k+1)]

theorem rawHat_nilpotent (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ)
    (A : RawMatrix g n) (k : ℕ) (h : A^(k+1) = 0) :
    rawHat g p hp n A ^ (k+1) = 0 := by
  rw [← rawHat_pow_succ, h, rawHat_zero]

/-- Difference between two successive matrices is controlled by the ACTUAL
operator norm on every finite Lp. In particular no factor proportional to
the number of copies appears in the Cauchy construction. -/
theorem rawHat_step_bound (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ)
    (A : RawMatrix g n) (B : RawMatrix g (n+1)) (δ : ℝ)
    (h : EndpointBound (cellWeight g (n+1)) (B-rawAlpha g n A) δ) :
    ‖rawHat g p hp (n+1) B - rawHat g p hp n A‖ ≤ δ := by
  rw [← rawHat_shift g p hp n A, ← rawHat_sub]
  exact rawHat_bound g p hp (n+1) _ δ h

/-- The weighted adjoint identity on arbitrary common tail steps for the
actual bounded operators, not merely the original matrices. -/
theorem rawHat_pair_step (g : CellLayout) (p q : Exponent)
    (hp : p.val ≠ ⊤) (hq : q.val ≠ ⊤) (n k : ℕ) (A : RawMatrix g n)
    (v u : RawVec g (n+k)) :
    pairing p q (rawHat g p hp n A (rawRealize g p (n+k) v)) (rawRealize g q (n+k) u) =
    pairing p q (rawRealize g p (n+k) v)
      (rawHat g q hq n (rawAdjoint (cellWeight g n) A) (rawRealize g q (n+k) u)) := by
  rw [rawHat_spec g p hp n A k v, rawHat_spec g q hq n _ k u, rawIter_adjoint]
  exact rawRealize_adjoint g p q (n+k) (rawIter g n A k) v u

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: RawTowerProjection.lean -/

/-! Actual bounded averaging projections at finite p, constructed by extending
explicit finite cell averages. The proof uses equal half weights, not an
unweighted Euclidean projection. In particular the projection converges in
norm on each finite Lp; no such claim is made at infinity. Uncompiled draft. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Matrix Topology
namespace PositiveInvariantSubspace.LJW

def rawCoarsen (g : CellLayout) (n : ℕ) (v : RawVec g (n+1)) : RawVec g n :=
  fun i => (v (g.slots n (.inl (i,false))) + v (g.slots n (.inl (i,true)))) / 2

def rawCoarsenLin (g : CellLayout) (n : ℕ) : RawVec g (n+1) →ₗ[ℂ] RawVec g n where
  toFun := rawCoarsen g n
  map_add' v u := by
    funext i
    simp only [rawCoarsen, Pi.add_apply]
    ring
  map_smul' c v := by
    funext i
    simp only [rawCoarsen, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem rawCoarsen_inclusion (g : CellLayout) (n : ℕ) (v : RawVec g n) :
    rawCoarsen g n (rawInclusion g n v) = v := by
  funext i
  simp only [rawCoarsen, rawInclusion, Equiv.symm_apply_apply, duplicateVector]
  ring

/-- The unweighted mean of the two values is exactly the weighted mean,
because both child cells have half of the parent measure. -/
theorem rawCoarsen_pair (g : CellLayout) (n : ℕ) (v : RawVec g (n+1)) (u : RawVec g n) :
    rawPair (cellWeight g n) (rawCoarsen g n v) u =
      rawPair (cellWeight g (n+1)) v (rawInclusion g n u) := by
  classical
  unfold rawPair
  rw [← (g.slots n).sum_comp (fun j => (cellWeight g (n+1) j : ℂ) * v j * star (rawInclusion g n u j))]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, cellWeight_slots,
    rawInclusion, Equiv.symm_apply_apply, duplicateWeight, duplicateVector, star_zero,
    mul_zero, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp only [rawCoarsen, Complex.ofReal_div]
  push_cast
  ring

private theorem half_mean_rpow (r : ℝ) (hr : 1 ≤ r) (a b : ℂ) :
    ‖(a+b)/2‖ ^ r ≤ (‖a‖ ^ r + ‖b‖ ^ r) / 2 := by
  have h : ‖(a+b)/2‖ ≤ (‖a‖+‖b‖)/2 := by
    rw [norm_div]
    norm_num only [Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right (norm_add_le a b) (by norm_num)
  calc
    _ ≤ ((‖a‖+‖b‖)/2) ^ r := Real.rpow_le_rpow (norm_nonneg _) h (by linarith)
    _ ≤ _ := by
      have hj := subprobability_rpow (ι := Bool) r hr (fun _ => (1/2 : ℝ))
        (fun s => if s then ‖b‖ else ‖a‖) (fun _ => by norm_num)
        (fun s => by cases s <;> simp) (by norm_num [Fintype.sum_bool])
      simp only [Fintype.sum_bool, Bool.false_eq_true, if_false, if_true] at hj
      convert hj using 1 <;> ring

/-- A finite-p averaging bound on actual Lebesgue Lp. Fresh cells are
ignored, and thus contribute nonnegative extra mass on the right. -/
theorem rawCoarsen_bound (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ)
    (v : RawVec g (n+1)) :
    ‖rawRealize g p n (rawCoarsen g n v)‖ ≤ ‖rawRealize g p (n+1) v‖ := by
  classical
  let r := p.val.toReal
  have hr : 1 ≤ r := finiteExponent_ge_one p hp
  have hpos : 0 ≤ ∑ i, cellWeight g n i * ‖rawCoarsen g n v i‖ ^ r :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (cellWeight_pos g n i).le (Real.rpow_nonneg (norm_nonneg _) _))
  rw [rawRealize_norm g p hp, rawRealize_norm g p hp]
  change (∑ i, cellWeight g n i * ‖rawCoarsen g n v i‖ ^ r) ^ r⁻¹ ≤
    (∑ j, cellWeight g (n+1) j * ‖v j‖ ^ r) ^ r⁻¹
  apply Real.rpow_le_rpow hpos _ (inv_nonneg.mpr (by linarith))
  rw [← (g.slots n).sum_comp (fun j => cellWeight g (n+1) j * ‖v j‖ ^ r)]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool, cellWeight_slots,
    duplicateWeight]
  calc
    _ ≤ ∑ i, cellWeight g n i *
        ((‖v (g.slots n (.inl (i,false)))‖ ^ r + ‖v (g.slots n (.inl (i,true)))‖ ^ r) / 2) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (half_mean_rpow r hr _ _) (cellWeight_pos g n i).le)
    _ = ∑ i, (cellWeight g n i / 2 * ‖v (g.slots n (.inl (i,false)))‖ ^ r +
        cellWeight g n i / 2 * ‖v (g.slots n (.inl (i,true)))‖ ^ r) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ _ := by
      apply le_add_of_le_of_nonneg
      · apply Finset.sum_le_sum
        intro i _
        exact le_of_eq (add_comm _ _)
      · apply Finset.sum_nonneg
        intro j _
        exact mul_nonneg (towerWidth_pos g n).le (Real.rpow_nonneg (norm_nonneg _) _)

/-- The replicated matrix and coarse averaging commute even for arbitrary
fine inputs on the reserve and with different values on sibling cells. -/
theorem rawCoarsen_alpha (g : CellLayout) (n : ℕ) (A : RawMatrix g n) (v : RawVec g (n+1)) :
    rawCoarsen g n (rawAlpha g n A *ᵥ v) = A *ᵥ rawCoarsen g n v := by
  classical
  have hcopy (i : Fin (g.d n)) (b : Bool) :
      (rawAlpha g n A *ᵥ v) (g.slots n (.inl (i,b))) =
        ∑ j, A i j * v (g.slots n (.inl (j,b))) := by
    rw [Matrix.mulVec_apply_eq_sum, ← (g.slots n).sum_comp
      (fun j => rawAlpha g n A (g.slots n (.inl (i,b))) j * v j)]
    cases b <;> simp [rawAlpha_slots, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_bool, duplicateMatrix]
  funext i
  simp only [rawCoarsen, hcopy, Matrix.mulVec_apply_eq_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Average from a later level back to the original level n. -/
def rawDown (g : CellLayout) (n : ℕ) : (k : ℕ) → RawVec g (n+k) →ₗ[ℂ] RawVec g n
  | 0 => LinearMap.id
  | k+1 => (rawDown g n k).comp (rawCoarsenLin g (n+k))

@[simp] theorem rawDown_inclusion (g : CellLayout) (n k : ℕ) (v : RawVec g (n+k)) :
    rawDown g n (k+1) (rawInclusion g (n+k) v) = rawDown g n k v := by
  change rawDown g n k (rawCoarsen g (n+k) (rawInclusion g (n+k) v)) = _
  rw [rawCoarsen_inclusion]

theorem rawDown_bound (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n k : ℕ)
    (v : RawVec g (n+k)) :
    ‖rawRealize g p n (rawDown g n k v)‖ ≤ ‖rawRealize g p (n+k) v‖ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    change ‖rawRealize g p n (rawDown g n k (rawCoarsen g (n+k) v))‖ ≤ _
    exact (ih (rawCoarsen g (n+k) v)).trans (rawCoarsen_bound g p hp (n+k) v)

theorem rawDown_alpha (g : CellLayout) (n k : ℕ) (A : RawMatrix g n) (v : RawVec g (n+k)) :
    rawDown g n k (rawIter g n A k *ᵥ v) = A *ᵥ rawDown g n k v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change rawDown g n k (rawCoarsen g (n+k) (rawAlpha g (n+k) (rawIter g n A k) *ᵥ v)) =
      A *ᵥ rawDown g n k (rawCoarsen g (n+k) v)
    rw [rawCoarsen_alpha]
    exact ih _

private def downGraph (g : CellLayout) (p : Exponent) (n k : ℕ) : Submodule ℂ (L p × L p) :=
  LinearMap.range ((rawLinear g p (n+k)).prod ((rawLinear g p n).comp (rawDown g n k)))

private theorem downGraph_mono (g : CellLayout) (p : Exponent) (n : ℕ) : Monotone (downGraph g p n) := by
  apply monotone_nat_of_le_succ
  rintro k _ ⟨v,rfl⟩
  refine ⟨rawInclusion g (n+k) v, Prod.ext (rawRealize_inclusion g p (n+k) v) ?_⟩
  change rawRealize g p n (rawDown g n (k+1) (rawInclusion g (n+k) v)) = _
  rw [rawDown_inclusion]
  rfl

def RawProjects (g : CellLayout) (p : Exponent) (n : ℕ) (P : Op ℂ (L p)) : Prop :=
  ∀ k (v : RawVec g (n+k)), P (rawRealize g p (n+k) v) = rawRealize g p n (rawDown g n k v)

/-- The projection is constructed from the averaging action itself, rather
than chosen from a hypothetical system of commuting projections. -/
theorem exists_rawProjection (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ) :
    ∃ P : Op ℂ (L p), RawProjects g p n P ∧ ‖P‖ ≤ 1 := by
  let G := ⨆ k, downGraph g p n k
  let e := (LinearMap.fst ℂ (L p) (L p)).comp G.subtype
  let f := (LinearMap.snd ℂ (L p) (L p)).comp G.subtype
  have point (k : ℕ) (v : RawVec g (n+k)) :
      (rawRealize g p (n+k) v,rawRealize g p n (rawDown g n k v)) ∈ G :=
    le_iSup (downGraph g p n) k (show _ ∈ downGraph g p n k from ⟨v,rfl⟩)
  have he : DenseRange e := by
    apply (rawTail_dense g p hp n).mono
    intro x hx
    obtain ⟨k,v,rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨_,point k v⟩,rfl⟩
  have hb (z : G) : ‖f z‖ ≤ 1 * ‖e z‖ := by
    obtain ⟨k,v,hv⟩ := (Submodule.mem_iSup_of_directed _ (downGraph_mono g p n).directed_le).mp z.property
    change ‖z.val.2‖ ≤ 1 * ‖z.val.1‖
    rw [← hv,one_mul]
    exact rawDown_bound g p hp n k v
  let P := f.extendOfNorm e
  have hP : RawProjects g p n P := fun k v =>
    LinearMap.extendOfNorm_eq he ⟨1,hb⟩ (⟨_,point k v⟩ : G)
  refine ⟨P,hP,ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_⟩
  apply (rawTail_dense g p hp n).induction (P := fun x => ‖P x‖ ≤ 1 * ‖x‖) _
    (isClosed_le (by fun_prop) (by fun_prop))
  intro x hx
  obtain ⟨k,v,rfl⟩ := Set.mem_iUnion.mp hx
  rw [hP k v,one_mul]
  exact rawDown_bound g p hp n k v

def rawProjection (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ) : Op ℂ (L p) :=
  (exists_rawProjection g p hp n).choose

theorem rawProjection_spec (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ) :
    RawProjects g p n (rawProjection g p hp n) ∧ ‖rawProjection g p hp n‖ ≤ 1 :=
  (exists_rawProjection g p hp n).choose_spec

theorem rawProjection_fixed (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ) (v : RawVec g n) :
    rawProjection g p hp n (rawRealize g p n v) = rawRealize g p n v :=
  (rawProjection_spec g p hp n).1 0 v

theorem rawProjection_idempotent (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ) :
    rawProjection g p hp n * rawProjection g p hp n = rawProjection g p hp n := by
  apply rawExt_on_tail g p hp n
  intro k v
  rw [mul_apply_eq_comp, (rawProjection_spec g p hp n).1 k v, rawProjection_fixed]

/-- On the whole actual finite-p space the averaging projection commutes with
the replicated operator at its own level, not just on vectors in that level. -/
theorem rawProjection_commutes (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (n : ℕ)
    (A : RawMatrix g n) :
    rawProjection g p hp n * rawHat g p hp n A = rawHat g p hp n A * rawProjection g p hp n := by
  apply rawExt_on_tail g p hp n
  intro k v
  rw [mul_apply_eq_comp, mul_apply_eq_comp, rawHat_spec g p hp n A k v,
    (rawProjection_spec g p hp n).1 k _, (rawProjection_spec g p hp n).1 k v, rawDown_alpha]
  exact (rawHat_spec g p hp n A 0 (rawDown g n k v)).symm

/-- Strong convergence of the concrete projections follows from the real
cell tower's norm density. This is not an assumption on approximation rates. -/
theorem rawProjection_tendsto (g : CellLayout) (p : Exponent) (hp : p.val ≠ ⊤) (x : L p) :
    Tendsto (fun n => rawProjection g p hp n x) atTop (𝓝 x) := by
  classical
  let V := rawDenseTower g p hp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (V.dense x) (ε/3) (by linarith)
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hy
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨v,hv⟩ := V.mono hm hn
  have hfixed : rawProjection g p hp m y = y := by
    rw [← hv]
    exact rawProjection_fixed g p hp m v
  have hc := (rawProjection g p hp m).le_opNorm (x-y)
  have hbound : ‖rawProjection g p hp m (x-y)‖ ≤ ‖x-y‖ := by
    calc
      _ ≤ ‖rawProjection g p hp m‖ * ‖x-y‖ := hc
      _ ≤ 1 * ‖x-y‖ := mul_le_mul_of_nonneg_right (rawProjection_spec g p hp m).2 (norm_nonneg _)
      _ = _ := one_mul _
  have he : rawProjection g p hp m x - x = rawProjection g p hp m (x-y) + (y-x) := by
    rw [map_sub,hfixed]
    abel
  rw [dist_eq_norm,he]
  have htriangle := norm_add_le (rawProjection g p hp m (x-y)) (y-x)
  rw [norm_sub_rev y x] at htriangle
  have hxy' : ‖x-y‖ < ε/3 := by simpa only [dist_eq_norm,dist_comm] using hxy
  linarith

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: RawCompanion.lean -/

/-! The actual general-m raw companion. The old verified characteristic
polynomial is reused at its full generality (any m≥2); specializing into
ordinary matrices gives the companion identity without a Hilbert norm.
The selector is written as an explicit supported sum so its degree
congruences are available for general power grading. New uncompiled source. -/
noncomputable section
open Polynomial
open scoped Matrix BigOperators ComplexOrder
namespace PositiveInvariantSubspace.LJW

abbrev CompanionMatrix (m d : ℕ) := Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ

def rawDiagonal {d : ℕ} (m : ℕ) (t : Matrix (Fin d) (Fin d) ℂ) : CompanionMatrix m d :=
  fun a b => if a.1 = b.1 then t a.2 b.2 else 0

/-- Actual coefficients, not a postulated companion equation. First index is
copy, second index is old coordinate; later the chain geometry orders them
lexicographically by old coordinate first. -/
def rawCompanion {d : ℕ} (m : ℕ) (t : Matrix (Fin d) (Fin d) ℂ) (η : ℝ) : CompanionMatrix m d :=
  fun a b =>
    (if a.1.val = 0 ∧ b.1.val = 0 then t a.2 b.2 else 0) +
    (if a.1.val = 0 ∧ b.1.val+1 = m then (η : ℂ) * t a.2 b.2 else 0) +
    (if a.1.val = b.1.val+1 ∧ a.2=b.2 then (η : ℂ) else 0)

private abbrev ScalarBlocks (m : ℕ) := Matrix (Fin m) (Fin m) ℂ[X]

private def rawSpecialize {m d : ℕ} (t : Matrix (Fin d) (Fin d) ℂ) :
    ScalarBlocks m →+* CompanionMatrix m d :=
  (Matrix.compRingEquiv (Fin m) (Fin d) ℂ).toRingHom.comp (aeval t).toRingHom.mapMatrix

private theorem rawSpecialize_scalar {m d : ℕ} (t : Matrix (Fin d) (Fin d) ℂ) (z : ℂ[X]) :
    rawSpecialize (m := m) t (algebraMap ℂ[X] (ScalarBlocks m) z) = rawDiagonal m (aeval t z) := by
  classical
  ext a b
  change (aeval t ((algebraMap ℂ[X] (ScalarBlocks m) z) a.1 b.1)) a.2 b.2 = _
  rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
  unfold rawDiagonal
  split <;> simp_all

private theorem rawSpecialize_X {m d : ℕ} (t : Matrix (Fin d) (Fin d) ℂ) :
    rawSpecialize (m := m) t (algebraMap ℂ[X] (ScalarBlocks m) X) = rawDiagonal m t := by
  rw [rawSpecialize_scalar, aeval_X]

private theorem rawSpecialize_C {m d : ℕ} (t : Matrix (Fin d) (Fin d) ℂ) (z : ℂ) :
    rawSpecialize (m := m) t (algebraMap ℂ[X] (ScalarBlocks m) (C z)) = z • 1 := by
  classical
  rw [rawSpecialize_scalar]
  ext a b
  simp [rawDiagonal, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
    Matrix.smul_apply, Prod.ext_iff, smul_eq_mul, ite_and]

private theorem rawSpecialize_comp {m d : ℕ} (t : Matrix (Fin d) (Fin d) ℂ) (η : ℝ) :
    rawSpecialize (m := m) t (scalarCompanion m X (C (η : ℂ))) = rawCompanion m t η := by
  classical
  ext a b
  change (aeval t (scalarCompanion m X (C (η : ℂ)) a.1 b.1)) a.2 b.2 = _
  dsimp only [scalarCompanion,rawCompanion]
  split_ifs <;> simp_all [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Matrix.add_apply, Matrix.mul_apply]

/-- General-m version of the old companion identity. It follows directly
from the already established general scalar characteristic polynomial. -/
theorem rawCompanion_identity {m d : ℕ} (hm : 2 ≤ m) (t : Matrix (Fin d) (Fin d) ℂ) (η : ℝ) :
    let B := rawCompanion m t η
    let D := rawDiagonal m t
    Commute D B ∧ B ^ m = D * (B ^ (m-1) + ((η : ℂ)^m) • 1) := by
  classical
  let M := scalarCompanion m X (C (η : ℂ))
  have ch := Matrix.aeval_self_charpoly M
  rw [show M.charpoly = _ from scalarCompanion_charpoly hm X (C (η : ℂ))] at ch
  simp only [map_sub, map_pow, map_mul, aeval_X, aeval_C] at ch
  have hh := congrArg (rawSpecialize t) ch
  simp only [map_sub, map_pow, map_mul, map_zero, M, rawSpecialize_comp, rawSpecialize_X, rawSpecialize_C] at hh
  have hc := congrArg (rawSpecialize t) (Algebra.commutes (R := ℂ[X]) (A := ScalarBlocks m) (X : ℂ[X]) M)
  simp only [map_mul, M, rawSpecialize_X, rawSpecialize_comp] at hc
  refine ⟨hc, ?_⟩
  rw [mul_add]
  rw [sub_sub, sub_eq_zero] at hh
  convert hh using 1
  simp only [Algebra.smul_def, mul_one, ← map_pow]
  exact congrArg (rawDiagonal m t * rawCompanion m t η ^ (m-1) + ·)
    (Algebra.commutes ((η : ℂ)^m) (rawDiagonal m t)).symm

theorem rawDiagonal_nilpotent {m d : ℕ} (t : Matrix (Fin d) (Fin d) ℂ) (ht : t^d=0) :
    rawDiagonal m t ^ d = 0 := by
  calc
    _ = rawSpecialize (m := m) t (algebraMap ℂ[X] (ScalarBlocks m) (X^d)) := by
      rw [map_pow, map_pow, rawSpecialize_X]
    _ = 0 := by
      rw [rawSpecialize_scalar, map_pow, aeval_X, ht]
      ext a b
      simp [rawDiagonal]

theorem rawCompanion_nilpotent {m d : ℕ} (hm : 2 ≤ m) (t : Matrix (Fin d) (Fin d) ℂ)
    (ht : t^d=0) (η : ℝ) : rawCompanion m t η ^ (m*d) = 0 := by
  obtain ⟨hc,he⟩ := rawCompanion_identity hm t η
  rw [pow_mul, he, (hc.pow_right _ |>.add_right ((Commute.one_right _).smul_right _)).mul_pow,
    rawDiagonal_nilpotent t ht, zero_mul]

theorem rawCompanion_positive {m d : ℕ} (t : Matrix (Fin d) (Fin d) ℂ) (η : ℝ)
    (ht : ∀ i j, 0 ≤ t i j) (hη : 0 ≤ η) : ∀ a b, 0 ≤ rawCompanion m t η a b := by
  intro a b
  unfold rawCompanion
  have hη' : 0 ≤ (η : ℂ) := by exact_mod_cast hη
  apply add_nonneg (add_nonneg ?_ ?_) ?_
  · split <;> simp [ht]
  · split
    · exact mul_nonneg hη' (ht _ _)
    · exact le_rfl
  · split <;> simp [hη']

/-- In the actual coordinate-first order, each nonzero companion edge
advances its grade by one when m≡1 mod N. We formulate the order by its
integer coordinate i*m+j, not by a chosen arbitrary product equivalence. -/
def rawCompanionIndex {m d : ℕ} (a : Fin m × Fin d) : ℕ := a.2.val*m+a.1.val

theorem rawCompanion_lower {m d : ℕ} (hm : 2 ≤ m) (t : Matrix (Fin d) (Fin d) ℂ) (η : ℝ)
    (ht : ∀ i j, i ≤ j → t i j = 0) (a b : Fin m × Fin d)
    (h : rawCompanionIndex a ≤ rawCompanionIndex b) : rawCompanion m t η a b = 0 := by
  have hma : a.1.val < m := a.1.isLt
  have hmb : b.1.val < m := b.1.isLt
  have oldle : a.2 ≤ b.2 := by
    by_contra! hn
    have hn' : b.2.val + 1 ≤ a.2.val := by omega
    have hmul := Nat.mul_le_mul_right m hn'
    unfold rawCompanionIndex at h
    rw [Nat.add_mul, one_mul] at hmul
    omega
  have hz := ht a.2 b.2 oldle
  have hshift : ¬ (a.1.val = b.1.val+1 ∧ a.2=b.2) := by
    rintro ⟨hs,he⟩
    unfold rawCompanionIndex at h
    rw [he] at h
    omega
  simp [rawCompanion,hz,hshift]

/-- Explicit selector in the standard geometric-inverse form, with no
coefficient growth uniformity asserted as η→0. -/
def rawGeomInverse (m d : ℕ) (η : ℝ) : ℂ[X] :=
  let a := C (((η : ℂ)^m)⁻¹)
  a * ∑ j ∈ Finset.range (m*d), (-a*X^(m-1))^j

def rawSelector (m d : ℕ) (η : ℝ) : ℂ[X] := X^m * rawGeomInverse m d η

private theorem rawGeomInverse_spec {m d : ℕ} (hm : 2 ≤ m) (t : Matrix (Fin d) (Fin d) ℂ)
    (ht : t^d=0) (η : ℝ) (hη : 0 < η) :
    let B := rawCompanion m t η
    (B^(m-1) + ((η : ℂ)^m) • 1) * aeval B (rawGeomInverse m d η) = 1 := by
  let B := rawCompanion m t η
  let c := (η : ℂ)^m
  let u : ℂ[X] := -C c⁻¹ * X^(m-1)
  let p : ℂ[X] := X^(m-1) + C c
  have hc : c ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hη.ne')
  have hp : p * C c⁻¹ = 1-u := by
    dsimp [p,u]
    rw [add_mul, ← C_mul, mul_inv_cancel₀ hc, map_one]
    ring
  have hpoly : p * rawGeomInverse m d η = 1-u^(m*d) := by
    change p * (C c⁻¹ * ∑ j ∈ Finset.range (m*d), u^j) = _
    rw [← mul_assoc,hp,mul_neg_geom_sum]
  have hB : B^(m*d)=0 := rawCompanion_nilpotent hm t ht η
  have hu : aeval B (u^(m*d))=0 := by
    have hmul : m*d ≤ (m-1)*(m*d) := by
      exact (by simpa using Nat.mul_le_mul_right (m*d) (show 1 ≤ m-1 by omega))
    have hpow : B^((m-1)*(m*d))=0 := pow_eq_zero_of_le hmul hB
    rw [show u^(m*d) = (-C c⁻¹)^(m*d)*X^((m-1)*(m*d)) by
      rw [pow_mul (X : ℂ[X])]; exact mul_pow ..]
    simp [hpow]
  have hprod : aeval B (p * rawGeomInverse m d η)=1 := by simp [hpoly,hu]
  have heval : aeval B p = B^(m-1)+c • 1 := by simp [p,Algebra.algebraMap_eq_smul_one]
  simpa only [map_mul,heval] using hprod

/-- A single explicit polynomial vanishes on the original t and realizes
all diagonal copies on the new companion, for ANY m≥max(2,d). -/
theorem rawSelector_spec {m d : ℕ} (hm : 2 ≤ m) (hd : d ≤ m)
    (t : Matrix (Fin d) (Fin d) ℂ) (ht : t^d=0) (η : ℝ) (hη : 0 < η) :
    aeval t (rawSelector m d η)=0 ∧
      aeval (rawCompanion m t η) (rawSelector m d η)=rawDiagonal m t := by
  have hn : t^m=0 := pow_eq_zero_of_le hd ht
  obtain ⟨_,hb⟩ := rawCompanion_identity hm t η
  have hi := rawGeomInverse_spec hm t ht η hη
  constructor
  · simp [rawSelector,hn]
  · simp only [rawSelector,map_mul,map_pow,aeval_X]
    rw [hb,mul_assoc,hi,mul_one]

/-- Exact polynomial expansion; all exponents can be read without invoking
an analytic contour or a coefficient estimate. -/
theorem rawSelector_expansion (m d : ℕ) (η : ℝ) :
    rawSelector m d η = ∑ j ∈ Finset.range (m*d),
      C ((((η : ℂ)^m)⁻¹) * (-((η : ℂ)^m)⁻¹)^j) * X^(m+(m-1)*j) := by
  unfold rawSelector rawGeomInverse
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let c := (((η : ℂ)^m)⁻¹)
  change X^m * (C c * (-C c * X^(m-1))^j) = C (c * (-c)^j) * X^(m+(m-1)*j)
  have hc : (-C c)^j = C ((-c)^j) := by simp
  rw [mul_pow, ← pow_mul, hc, map_mul, pow_add]
  ring

/-- Every selector coefficient not in the displayed arithmetic progression
vanishes. This is the finite selector degree statement needed for powers. -/
theorem rawSelector_coeff_zero (m d : ℕ) (η : ℝ) (i : ℕ)
    (h : ∀ j < m*d, m+(m-1)*j ≠ i) : (rawSelector m d η).coeff i=0 := by
  rw [rawSelector_expansion]
  simp only [finsetSum_coeff, coeff_C_mul_X_pow]
  apply Finset.sum_eq_zero
  intro j hj
  simp [(h j (Finset.mem_range.mp hj)).symm]

/-- Congruence preservation for the general period, provided m≡1 modulo K.
We use divisibility of m−1, equivalent when m≥1. -/
theorem rawSelector_degrees {m d K : ℕ} (hm : 2 ≤ m) (hK : K ∣ m-1) (η : ℝ) (i : ℕ)
    (hi : (rawSelector m d η).coeff i ≠ 0) : m ≤ i ∧ K ∣ i-1 := by
  have h : ∃ j < m*d, m+(m-1)*j=i := by
    by_contra! h
    exact hi (rawSelector_coeff_zero m d η i h)
  obtain ⟨j,_,rfl⟩ := h
  constructor
  · omega
  · have he : m+(m-1)*j-1=(m-1)*(j+1) := by
      rw [Nat.mul_succ]
      omega
    rw [he]
    exact dvd_mul_of_dvd_left hK _

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: RawEndpointAlgebra.lean -/

/-! Weighted endpoint bounds form a submultiplicative matrix bound. These
lemmas give actual perturbation estimates, including the full weighted
pairing of two L¹ tests. They are used before selecting any chain weights.
The source is new and has not yet been elaborated against the pinned library. -/
noncomputable section
open scoped Matrix BigOperators ComplexOrder
namespace PositiveInvariantSubspace.LJW

section EndpointAlgebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem endpoint_one (w : ι → ℝ) : EndpointBound w (1 : Matrix ι ι ℂ) 1 := by
  classical
  refine ⟨zero_le_one, ?_, ?_⟩
  · intro i
    simp [Matrix.one_apply, apply_ite norm]
  · intro j
    simp [Matrix.one_apply, apply_ite norm, mul_ite]

theorem endpoint_smul (w : ι → ℝ) (A : Matrix ι ι ℂ) (a : ℂ) (M : ℝ)
    (h : EndpointBound w A M) : EndpointBound w (a • A) (‖a‖ * M) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.1, ?_, ?_⟩
  · intro i
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.2.1 i) (norm_nonneg _)
  · intro j
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul]
    simp_rw [show ∀ i : ι, w i * (‖a‖ * ‖A i j‖) = ‖a‖ * (w i * ‖A i j‖) by intro; ring]
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.2.2 j) (norm_nonneg _)

theorem endpoint_mul (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A B : Matrix ι ι ℂ) (M P : ℝ)
    (hA : EndpointBound w A M) (hB : EndpointBound w B P) :
    EndpointBound w (A * B) (M * P) := by
  classical
  have hentry (i j : ι) : ‖(A * B) i j‖ ≤ ∑ k, ‖A i k‖ * ‖B k j‖ := by
    rw [Matrix.mul_apply]
    simpa only [norm_mul] using (norm_sum_le (s := Finset.univ) (f := fun k => A i k * B k j))
  refine ⟨mul_nonneg hA.1 hB.1, ?_, ?_⟩
  · intro i
    calc
      _ ≤ ∑ j, ∑ k, ‖A i k‖ * ‖B k j‖ := Finset.sum_le_sum (fun j _ => hentry i j)
      _ = ∑ k, ‖A i k‖ * ∑ j, ‖B k j‖ := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ ∑ k, ‖A i k‖ * P := Finset.sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_left (hB.2.1 k) (norm_nonneg _))
      _ = (∑ k, ‖A i k‖) * P := by rw [Finset.sum_mul]
      _ ≤ M * P := mul_le_mul_of_nonneg_right (hA.2.1 i) hB.1
  · intro j
    calc
      _ ≤ ∑ i, w i * ∑ k, ‖A i k‖ * ‖B k j‖ := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hentry i j) (hw i))
      _ = ∑ k, (∑ i, w i * ‖A i k‖) * ‖B k j‖ := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ ≤ ∑ k, (M * w k) * ‖B k j‖ := Finset.sum_le_sum (fun k _ =>
        mul_le_mul_of_nonneg_right (hA.2.2 k) (norm_nonneg _))
      _ = M * ∑ k, w k * ‖B k j‖ := by simp only [Finset.mul_sum, mul_assoc]
      _ ≤ M * (P * w j) := mul_le_mul_of_nonneg_left (hB.2.2 j) hA.1
      _ = _ := by ring

theorem endpoint_pow (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A : Matrix ι ι ℂ) (M : ℝ) (hA : EndpointBound w A M) (n : ℕ) :
    EndpointBound w (A^n) (M^n) := by
  induction n with
  | zero => simpa using endpoint_one w
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact endpoint_mul w hw _ _ _ _ ih hA

/-- A common endpoint telescoping estimate independent of the dimension. -/
theorem endpoint_pow_sub (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A B : Matrix ι ι ℂ) (hA : EndpointBound w A 1) (hB : EndpointBound w B 1)
    (ε : ℝ) (hε : EndpointBound w (A-B) ε) (n : ℕ) :
    EndpointBound w (A^n-B^n) ((n : ℝ)*ε) := by
  induction n with
  | zero => simpa using endpoint_zero w 0 le_rfl hw
  | succ n ih =>
    have h1 := endpoint_mul w hw (A^n-B^n) A ((n : ℝ)*ε) 1 ih hA
    have hBn : EndpointBound w (B^n) 1 := by simpa using endpoint_pow w hw B 1 hB n
    have h2 := endpoint_mul w hw (B^n) (A-B) 1 ε hBn hε
    have h := endpoint_add w hw _ _ _ _ h1 h2
    have he : (A^n-B^n)*A+B^n*(A-B) = A^(n+1)-B^(n+1) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub]
      abel
    rw [he] at h
    simpa only [Nat.cast_succ, mul_one, one_mul, add_mul] using h

/-- Sum bound for a finite collection of arbitrary matrices, including empty support. -/
theorem endpoint_sum {κ : Type*} (s : Finset κ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A : κ → Matrix ι ι ℂ) (c : κ → ℝ)
    (h : ∀ k ∈ s, EndpointBound w (A k) (c k)) :
    EndpointBound w (∑ k ∈ s, A k) (∑ k ∈ s, c k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using endpoint_zero w 0 le_rfl hw
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact endpoint_add w hw _ _ _ _ (h k (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Finite polynomial bound without an assumption that the polynomial
itself is a contraction. The coefficients may depend on a jet. -/
theorem endpoint_poly_sum (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A : Matrix ι ι ℂ) (hA : EndpointBound w A 1) (c : ℕ → ℂ) (d : ℕ) :
    EndpointBound w (∑ j ∈ Finset.range d, c j • A^j) (∑ j ∈ Finset.range d, ‖c j‖) := by
  apply endpoint_sum _ w hw
  intro j _
  simpa using endpoint_smul w (A^j) (c j) (1^j) (endpoint_pow w hw A 1 hA j)

/-- Polynomial Lipschitz bound on endpoint contractions, valid also for a
finite jet with no analytic convergence hypothesis. -/
theorem endpoint_poly_sub (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (A B : Matrix ι ι ℂ) (hA : EndpointBound w A 1) (hB : EndpointBound w B 1)
    (ε : ℝ) (hε : EndpointBound w (A-B) ε) (c : ℕ → ℂ) (d : ℕ) :
    EndpointBound w ((∑ j ∈ Finset.range d, c j • A^j) - (∑ j ∈ Finset.range d, c j • B^j))
      ((∑ j ∈ Finset.range d, ‖c j‖ * (j : ℝ))*ε) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  simp_rw [← smul_sub]
  apply endpoint_sum _ w hw
  intro j _
  simpa only [mul_assoc] using endpoint_smul w (A^j-B^j) (c j) ((j : ℝ)*ε)
    (endpoint_pow_sub w hw A B hA hB ε hε j)

/-- A small uniform entry bound gives an explicit endpoint bound after the
weights are fixed. In particular no estimate is claimed uniformly as the
least cell measure tends to zero. -/
theorem endpoint_uniform_entries (w : ι → ℝ) (ω : ℝ) (hω : 0 < ω)
    (hw : ∀ i, ω ≤ w i) (A : Matrix ι ι ℂ) (e : ℝ) (he : 0 ≤ e)
    (hA : ∀ i j, ‖A i j‖ ≤ e) :
    EndpointBound w A (e * max (Fintype.card ι : ℝ) ((∑ i, w i) / ω)) := by
  classical
  let C := max (Fintype.card ι : ℝ) ((∑ i, w i) / ω)
  have hC : 0 ≤ C := (Nat.cast_nonneg (α := ℝ) _).trans (le_max_left _ _)
  refine ⟨mul_nonneg he hC, ?_, ?_⟩
  · intro i
    calc
      _ ≤ ∑ _j : ι, e := Finset.sum_le_sum (fun j _ => hA i j)
      _ = e * (Fintype.card ι : ℝ) := by simp [mul_comm]
      _ ≤ e * C := mul_le_mul_of_nonneg_left (le_max_left _ _) he
  · intro j
    have hsum : (∑ i, w i) ≤ C * ω := (div_le_iff₀ hω).mp (le_max_right _ _)
    calc
      _ ≤ ∑ i, w i * e := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hA i j) (hω.le.trans (hw i)))
      _ = e * ∑ i, w i := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ e * (C * ω) := mul_le_mul_of_nonneg_left hsum he
      _ ≤ e * C * w j := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hw j) (mul_nonneg he hC)

/-- Pointwise magnitude control from a raw weighted L¹ test. -/
theorem rawL1_entry_bound (w : ι → ℝ) (ω : ℝ) (hω : 0 < ω)
    (hw : ∀ i, ω ≤ w i) (v : ι → ℂ) (i : ι) : ‖v i‖ ≤ rawL1 w v / ω := by
  rw [le_div_iff₀ hω, mul_comm]
  calc
    ω * ‖v i‖ ≤ w i * ‖v i‖ := mul_le_mul_of_nonneg_right (hw i) (norm_nonneg _)
    _ ≤ rawL1 w v := Finset.single_le_sum (fun j _ => mul_nonneg (hω.le.trans (hw j)) (norm_nonneg _))
      (Finset.mem_univ i)

/-- Full weighted pairing bound, not a compression bound. The factor
1/ω is essential for two independent weighted L¹ tests. -/
theorem endpoint_pair_bound (w : ι → ℝ) (ω : ℝ) (hω : 0 < ω)
    (hw : ∀ i, ω ≤ w i) (A : Matrix ι ι ℂ) (M : ℝ)
    (hA : EndpointBound w A M) (v u : ι → ℂ) :
    ‖rawPair w (A *ᵥ v) u‖ ≤ M * rawL1 w v * rawL1 w u / ω := by
  have hwn : ∀ i, 0 ≤ w i := fun i => hω.le.trans (hw i)
  have hu : 0 ≤ rawL1 w u := Finset.sum_nonneg (fun i _ => mul_nonneg (hwn i) (norm_nonneg _))
  have hv : 0 ≤ rawL1 w v := Finset.sum_nonneg (fun i _ => mul_nonneg (hwn i) (norm_nonneg _))
  have hi (i : ι) := endpoint_rawInf w A M (rawL1 w v / ω) hA
    (div_nonneg hv hω.le) v (rawL1_entry_bound w ω hω hw v) i
  unfold rawPair
  calc
    _ ≤ ∑ i, ‖(w i : ℂ) * (A *ᵥ v) i * star (u i)‖ := norm_sum_le _ _
    _ = ∑ i, w i * ‖(A *ᵥ v) i‖ * ‖u i‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hwn i), norm_star]
    _ ≤ ∑ i, w i * (M * (rawL1 w v / ω)) * ‖u i‖ := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hi i) (hwn i)) (norm_nonneg _))
    _ = M * rawL1 w v * rawL1 w u / ω := by
      unfold rawL1
      rw [show M * (∑ i, w i * ‖v i‖) * (∑ i, w i * ‖u i‖) / ω =
        (M * ((∑ i, w i * ‖v i‖) / ω)) * (∑ i, w i * ‖u i‖) by ring]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

end EndpointAlgebra
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: RawTriangular.lean -/

/-! Direct finite-matrix support and observation lemmas. No Hilbert norm,
compression-rank hypothesis or asserted finite Reach enters these statements.
The boundary of a power is nonzero for a strictly lower triangular matrix
with nonzero first subdiagonal; this gives both coefficient maps used in the
complete path argument. New proof-body source, not yet compiled. -/
noncomputable section
open scoped Matrix BigOperators ComplexOrder
namespace PositiveInvariantSubspace.LJW

abbrev SquareMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- All entries with coordinate difference less than k vanish. -/
def LowerWidth {d : ℕ} (A : SquareMatrix d) (k : ℕ) : Prop :=
  ∀ i j : Fin d, i.val < j.val+k → A i j=0

/-- The matrix product has the sum of the two widths. -/
theorem lowerWidth_mul {d r s : ℕ} (A B : SquareMatrix d)
    (hA : LowerWidth A r) (hB : LowerWidth B s) : LowerWidth (A*B) (r+s) := by
  classical
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : i.val < k.val+r
  · rw [hA i k h, zero_mul]
  · have hk : k.val < j.val+s := by omega
    rw [hB k j hk, mul_zero]

theorem lowerWidth_one (d : ℕ) : LowerWidth (1 : SquareMatrix d) 0 := by
  intro i j h
  have hn : i ≠ j := by intro e; subst j; omega
  simp [Matrix.one_apply,hn]

theorem lowerWidth_pow {d : ℕ} (A : SquareMatrix d) (hA : LowerWidth A 1) (n : ℕ) :
    LowerWidth (A^n) n := by
  induction n with
  | zero => simpa using lowerWidth_one d
  | succ n ih =>
    rw [pow_succ]
    exact lowerWidth_mul _ _ ih hA

theorem rawLower_nilpotent {d : ℕ} (A : SquareMatrix d) (hA : LowerWidth A 1) : A^d=0 := by
  ext i j
  exact lowerWidth_pow A hA d i j (by omega)

/-- The one possible intermediate vertex on the first surviving diagonal
of A^(n+1) is j+n; no cancellation of paths is possible on that diagonal. -/
theorem lowerWidth_boundary {d : ℕ} (A : SquareMatrix d) (hA : LowerWidth A 1)
    (n : ℕ) (i j : Fin d) (hij : i.val=j.val+n+1) :
    (A^(n+1)) i j = A i ⟨j.val+n,by omega⟩ * (A^n) ⟨j.val+n,by omega⟩ j := by
  classical
  let k : Fin d := ⟨j.val+n,by omega⟩
  rw [pow_succ', Matrix.mul_apply, Finset.sum_eq_single k]
  · intro l _ hne
    by_cases hl : l.val<j.val+n
    · rw [lowerWidth_pow A hA n l j hl,mul_zero]
    · have hv : l.val≠j.val+n := fun he => hne (Fin.ext he)
      have hh : i.val<l.val+1 := by omega
      rw [hA i l hh,zero_mul]
  · simp

theorem lowerWidth_boundary_ne {d : ℕ} (A : SquareMatrix d) (hA : LowerWidth A 1)
    (hsub : ∀ i j : Fin d, i.val=j.val+1 → A i j≠0)
    (n : ℕ) (i j : Fin d) (hij : i.val=j.val+n) : (A^n) i j≠0 := by
  induction n generalizing i with
  | zero =>
    have h : i=j := Fin.ext (by omega)
    subst i
    simp
  | succ n ih =>
    rw [lowerWidth_boundary A hA n i j (by omega)]
    exact mul_ne_zero (hsub _ _ (by omega)) (ih _ rfl)

/-- The last coordinate observations are an injective linear coefficient
map. This is the direct matrix version of the F polynomial in run05–09.
The statement uses all input coordinates, not just the first one. -/
theorem last_observation_injective {d : ℕ} (A : SquareMatrix d) (hd : 0<d)
    (hA : LowerWidth A 1) (hsub : ∀ i j : Fin d, i.val=j.val+1 → A i j≠0)
    (v : Fin d → ℂ)
    (hzero : ∀ n<d, (A^n *ᵥ v) ⟨d-1,by omega⟩=0) : v=0 := by
  classical
  let last : Fin d := ⟨d-1,by omega⟩
  have hall (j : ℕ) : ∀ i : Fin d, i.val=j → v i=0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro i hi
      have hiLt := i.isLt
      let n := d-1-j
      have hn : n<d := by dsimp [n]; omega
      have hlast : last.val=i.val+n := by dsimp [last,n]; omega
      have hz : (A^n *ᵥ v) last=0 := hzero n hn
      rw [Matrix.mulVec_apply_eq_sum, Finset.sum_eq_single i] at hz
      · exact (mul_eq_zero.mp hz).resolve_left (lowerWidth_boundary_ne A hA hsub n last i hlast)
      · intro k _ hk
        by_cases hlt : k.val<j
        · rw [ih k.val hlt k rfl,mul_zero]
        · have hne : k.val≠j := fun he => hk (Fin.ext (he.trans hi.symm))
          have hsmall : last.val<k.val+n := by omega
          rw [lowerWidth_pow A hA n last k hsmall,zero_mul]
      · simp
  funext i
  exact hall i.val i rfl

/-- The first column observations are the corresponding injective map for
H. The coefficients y may already contain the positive cell weights and
complex conjugation, so this lemma covers the actual weighted pairing. -/
theorem first_observation_injective {d : ℕ} (A : SquareMatrix d) (hd : 0<d)
    (hA : LowerWidth A 1) (hsub : ∀ i j : Fin d, i.val=j.val+1 → A i j≠0)
    (y : Fin d → ℂ)
    (hzero : ∀ n<d, (∑ i, y i * (A^n) i ⟨0,hd⟩)=0) : y=0 := by
  classical
  let first : Fin d := ⟨0,hd⟩
  have hall (j : ℕ) : ∀ i : Fin d, d-1-i.val=j → y i=0 := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro i hi
      have hiLt := i.isLt
      have hz : (∑ k, y k*(A^i.val) k first)=0 := hzero i.val i.isLt
      rw [Finset.sum_eq_single i] at hz
      · exact (mul_eq_zero.mp hz).resolve_right (lowerWidth_boundary_ne A hA hsub i.val i first (by simp [first]))
      · intro k _ hk
        have hkLt := k.isLt
        by_cases hlt : k.val < i.val
        · have hh : k.val<first.val+i.val := by simpa [first] using hlt
          rw [lowerWidth_pow A hA i.val k first hh,mul_zero]
        · have hne : k.val≠i.val := fun he => hk (Fin.ext he)
          have hrev : d-1-k.val<j := by omega
          rw [ih _ hrev k rfl,zero_mul]
      · simp
  funext i
  exact hall (d-1-i.val) i rfl

/-- General companion: every coordinate on the first subdiagonal really
is positive. The two cases are shifts inside a copy-column and the corner
coupling between consecutive old coordinates. -/
theorem rawCompanion_subdiagonal {m d : ℕ} (hm : 2 ≤ m) (t : SquareMatrix d) (η : ℝ)
    (hη : 0<η) (ht : ∀ i j : Fin d, i.val=j.val+1 → 0<t i j)
    (a b : Fin m × Fin d) (h : rawCompanionIndex a=rawCompanionIndex b+1) :
    0<rawCompanion m t η a b := by
  have hη' : 0<(η:ℂ) := by exact_mod_cast hη
  have ha := a.1.isLt
  have hb := b.1.isLt
  unfold rawCompanionIndex at h
  have hab : b.2.val≤a.2.val := by
    by_contra! hh
    have hp := Nat.mul_le_mul_right m (show a.2.val+1≤b.2.val by omega)
    rw [Nat.add_mul,one_mul] at hp
    omega
  by_cases he : a.2=b.2
  · have hs : a.1.val=b.1.val+1 := by rw [he] at h; omega
    have hz : a.1.val≠0 := by omega
    simp [rawCompanion,he,hs,hz,hη']
  · have hne : a.2.val≠b.2.val := fun hh => he (Fin.ext hh)
    have hl : b.2.val+1≤a.2.val := by omega
    have hu : a.2.val≤b.2.val+1 := by
      by_contra! hh
      have hp := Nat.mul_le_mul_right m (show b.2.val+2≤a.2.val by omega)
      rw [Nat.add_mul,two_mul] at hp
      omega
    have hs : a.2.val=b.2.val+1 := by omega
    rw [hs,Nat.add_mul,one_mul] at h
    have haz : a.1.val=0 := by omega
    have hbl : b.1.val+1=m := by omega
    have hbz : b.1.val≠0 := by omega
    have hno : a.1.val≠b.1.val+1 := by omega
    simpa [rawCompanion,haz,hbl,hbz,hno,he] using mul_pos hη' (ht a.2 b.2 hs)

/-- Explicit support of the companion perturbation: its difference from
the zero-coupling limit is exactly linear in η. -/
def companionCoupling {m d : ℕ} (t : SquareMatrix d) : CompanionMatrix m d :=
  fun a b => (if a.1.val=0 ∧ b.1.val+1=m then t a.2 b.2 else 0) +
    (if a.1.val=b.1.val+1 ∧ a.2=b.2 then 1 else 0)

theorem rawCompanion_diff {m d : ℕ} (t : SquareMatrix d) (η : ℝ) :
    rawCompanion m t η-rawCompanion m t 0=(η:ℂ) • companionCoupling t := by
  ext a b
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,rawCompanion,companionCoupling]
  split_ifs <;> simp <;> ring

/-- After the complete geometry fixes all weights, the raw companion can
be made arbitrarily close to its zero-coupling limit in BOTH endpoint bounds. -/
theorem rawCompanion_small {m d : ℕ} (t : SquareMatrix d) (w : Fin m × Fin d → ℝ)
    (ω : ℝ) (hω : 0<ω) (hw : ∀ i, ω≤w i) (ε : ℝ) (hε : 0<ε) :
    ∃ η : ℝ, 0<η ∧ EndpointBound w (rawCompanion m t η-rawCompanion m t 0) (ε/2) := by
  classical
  let e : ℝ := 1+∑ a : Fin m × Fin d, ∑ b : Fin m × Fin d, ‖companionCoupling t a b‖
  have he : 0<e := by dsimp [e]; positivity
  have hent (a b : Fin m × Fin d) : ‖companionCoupling t a b‖≤e := by
    have h1 : ‖companionCoupling t a b‖≤∑ j : Fin m × Fin d, ‖companionCoupling t a j‖ :=
      Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ b)
    have h2 : (∑ j : Fin m × Fin d, ‖companionCoupling t a j‖)≤
        ∑ i : Fin m × Fin d, ∑ j : Fin m × Fin d, ‖companionCoupling t i j‖ :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => norm_nonneg _)) (Finset.mem_univ a)
    exact h1.trans (h2.trans (by dsimp [e]; linarith))
  let C := e * max (Fintype.card (Fin m × Fin d) : ℝ) ((∑ i, w i)/ω)
  have hC : 0≤C := by
    apply mul_nonneg he.le
    exact (Nat.cast_nonneg (α := ℝ) _).trans (le_max_left _ _)
  have hbound : EndpointBound w (companionCoupling t) C := endpoint_uniform_entries w ω hω hw _ e he.le hent
  let η : ℝ := ε/(2*(C+1))
  have hη : 0<η := by dsimp [η]; positivity
  refine ⟨η,hη,?_⟩
  rw [rawCompanion_diff]
  have hscaled := endpoint_smul w (companionCoupling t) (η:ℂ) C hbound
  rw [Complex.norm_real,Real.norm_of_nonneg hη.le] at hscaled
  apply endpoint_mono (fun i => hω.le.trans (hw i)) hscaled
  calc
    η*C ≤ η*(C+1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
    _ = ε/2 := by dsimp [η]; field_simp [show C+1≠0 by positivity]

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: GradedChains.lean -/

/-! A redundant, explicit CRT schedule suffices. Use K chains (not just
K/gcd(N,K)) whose lengths are N times separatedLength K C i. The dimension
is fixed by N,K,C and the old dimension before any tolerance is chosen.
This removes the need to formalize a minimal set of residue representatives.
New proof scripts, not yet compiled. -/
noncomputable section
open scoped Matrix BigOperators ComplexOrder
namespace PositiveInvariantSubspace.LJW

/-- A nonzero matrix entry shifts the coordinate residue by q. -/
def GradedWidth {d : ℕ} (A : SquareMatrix d) (N q : ℕ) : Prop :=
  ∀ i j, A i j≠0 → Nat.ModEq N i.val (j.val+q)

theorem gradedWidth_mul {d N r s : ℕ} (A B : SquareMatrix d)
    (hA : GradedWidth A N r) (hB : GradedWidth B N s) :
    GradedWidth (A*B) N (r+s) := by
  classical
  intro i j hn
  by_contra hg
  apply hn
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases ha : A i l=0
  · rw [ha,zero_mul]
  · by_cases hb : B l j=0
    · rw [hb,mul_zero]
    · have h := (hA i l ha).trans ((hB l j hb).add_right r)
      exact False.elim (hg (by simpa only [Nat.add_assoc,Nat.add_comm s r] using h))

theorem gradedWidth_one (d N : ℕ) : GradedWidth (1 : SquareMatrix d) N 0 := by
  intro i j h
  have he : i=j := by
    by_contra hn
    exact h (by simp [Matrix.one_apply,hn])
  subst j
  simpa using (Nat.ModEq.refl (n := N) i.val)

theorem gradedWidth_pow {d N : ℕ} (A : SquareMatrix d) (hA : GradedWidth A N 1) (n : ℕ) :
    GradedWidth (A^n) N n := by
  induction n with
  | zero => simpa using gradedWidth_one d N
  | succ n ih =>
    rw [pow_succ]
    exact gradedWidth_mul _ _ ih hA

/-- The companion uses the actual coordinate-first order; wrapping from
copy m-1 to copy 0 advances by one precisely when m≡1 modulo N. -/
theorem rawCompanion_graded {m d N : ℕ} (hm : Nat.ModEq N m 1)
    (t : SquareMatrix d) (ht : GradedWidth t N 1) (η : ℝ)
    (a b : Fin m × Fin d) (hn : rawCompanion m t η a b≠0) :
    Nat.ModEq N (rawCompanionIndex a) (rawCompanionIndex b+1) := by
  have hcoord (c : Fin m × Fin d) : Nat.ModEq N (rawCompanionIndex c) (c.2.val+c.1.val) := by
    simpa [rawCompanionIndex] using ((hm.mul_left c.2.val).add_right c.1.val)
  by_contra hg
  apply hn
  unfold rawCompanion
  have hfirst : (if a.1.val=0 ∧ b.1.val=0 then t a.2 b.2 else 0)=0 := by
    split
    · rename_i h
      by_contra htne
      have hc : Nat.ModEq N (a.2.val+a.1.val) (b.2.val+b.1.val+1) := by
        simpa [h.1,h.2] using ht a.2 b.2 htne
      exact hg ((hcoord a).trans (hc.trans ((hcoord b).add_right 1).symm))
    · rfl
  have hwrap : (if a.1.val=0 ∧ b.1.val+1=m then (η:ℂ)*t a.2 b.2 else 0)=0 := by
    split
    · rename_i h
      by_contra htne
      have htn : t a.2 b.2≠0 := fun hz => htne (by simp [hz])
      have hc : Nat.ModEq N (a.2.val+a.1.val) (b.2.val+b.1.val+1) := by
        rw [h.1,add_zero, Nat.add_assoc,h.2]
        exact (ht a.2 b.2 htn).trans (hm.symm.add_left b.2.val)
      exact hg ((hcoord a).trans (hc.trans ((hcoord b).add_right 1).symm))
    · rfl
  have hshift : (if a.1.val=b.1.val+1 ∧ a.2=b.2 then (η:ℂ) else 0)=0 := by
    split
    · rename_i h
      have hc : Nat.ModEq N (a.2.val+a.1.val) (b.2.val+b.1.val+1) := by
        rw [h.1,h.2,Nat.add_assoc]
      exact False.elim (hg ((hcoord a).trans (hc.trans ((hcoord b).add_right 1).symm)))
    · rfl
  rw [hfirst,hwrap,hshift,add_zero,add_zero]

/-- Each coefficient of F(z)H(z) on a compatible sector is supported at a
multiple of gcd(N,k). These two lemmas formalize the individual factors. -/
theorem graded_last_observation {d N g : ℕ} (A : SquareMatrix d) (hA : GradedWidth A N 1)
    (hg : g∣N) (a : Fin d) (ha : Nat.ModEq g a.val 0) (r n : ℕ) (v : Fin d→ℂ)
    (hv : ∀ j, v j≠0 → Nat.ModEq g j.val r)
    (hz : (A^n *ᵥ v) a≠0) : Nat.ModEq g (r+n) 0 := by
  classical
  by_contra hn
  apply hz
  rw [Matrix.mulVec_apply_eq_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : v j=0
  · rw [hj,mul_zero]
  · by_cases ht : (A^n) a j=0
    · rw [ht,zero_mul]
    · have h1 := ((gradedWidth_pow A hA n) a j ht).of_dvd hg
      have h2 := h1.trans ((hv j hj).add_right n)
      exact False.elim (hn (h2.symm.trans ha))

theorem graded_first_observation {d N g : ℕ} (A : SquareMatrix d) (hA : GradedWidth A N 1)
    (hg : g∣N) (b : Fin d) (hb : Nat.ModEq g b.val 0) (r n : ℕ) (y : Fin d→ℂ)
    (hy : ∀ i, y i≠0 → Nat.ModEq g i.val r)
    (hz : (∑ i, y i*(A^n) i b)≠0) : Nat.ModEq g n r := by
  classical
  by_contra hn
  apply hz
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : y i=0
  · rw [hi,zero_mul]
  · by_cases ht : (A^n) i b=0
    · rw [ht,mul_zero]
    · have h1 := ((gradedWidth_pow A hA n) i b ht).of_dvd hg
      have h2 := h1.trans (hb.add_right n)
      have h3 : Nat.ModEq g n i.val := by simpa using h2.symm
      exact False.elim (hn (h3.trans (hy i hi)))

/-- Retaining all K indices is harmless, even when residues repeat. Every
full path still occupies a disjoint exponent window. -/
def gradedLength (N K C i : ℕ) : ℕ := N * separatedLength K C i

theorem gradedLength_dvd (N K C i : ℕ) : N∣gradedLength N K C i := ⟨_,rfl⟩

theorem gradedLength_mod (N K C i k : ℕ) (hk : k∣K) :
    Nat.ModEq k (gradedLength N K C i) (N*i) := by
  have h : Nat.ModEq k (separatedLength K C i) i := separatedLength_mod K C i k hk
  exact h.mul_left N

theorem gradedLength_gap (N K C i j D : ℕ) (hN : 0<N) (hD : D≤K*C) (hij : i<j) :
    gradedLength N K C i+D<gradedLength N K C j := by
  have h := Nat.mul_lt_mul_of_pos_left (separatedLength_gap K C i j D hD hij) hN
  rw [Nat.mul_add] at h
  have hd : D≤N*D := by
    simpa using Nat.mul_le_mul_right D (show 1≤N by omega)
  unfold gradedLength
  omega

/-- Elementary gcd congruence, including the boundary gcd(N,k)=k.
This is an actual residue witness in [0,k), not a hypothesized CRT cover. -/
theorem gradedResidue_exists (N k j : ℕ) (hk : 0<k) (hj : Nat.gcd N k∣j) :
    ∃ i<k, Nat.ModEq k (N*i+j) 0 := by
  let g := Nat.gcd N k
  have hle : g≤k := Nat.le_of_dvd hk (Nat.gcd_dvd_right N k)
  rcases lt_or_eq_of_le hle with hlt|he
  · obtain ⟨q,hq⟩ := hj
    obtain ⟨m,hm,hm'⟩ := Nat.exists_mul_mod_eq_gcd (n := N) (k := k) hlt
    let v := m*(q*(k-1))
    let i := v%k
    refine ⟨i,Nat.mod_lt _ hk,?_⟩
    have hmg : Nat.ModEq k (N*m) g := by
      change N*m%k=g%k
      rw [hm',Nat.mod_eq_of_lt hlt]
    have hmul : Nat.ModEq k (N*v) (g*(q*(k-1))) := by
      simpa only [v,mul_assoc] using hmg.mul_right (q*(k-1))
    have hred : Nat.ModEq k (N*i) (g*(q*(k-1))) :=
      ((Nat.mod_modEq v k).mul_left N).trans hmul
    have hq' : j=g*q := hq
    have hsum : g*(q*(k-1))+j=k*(g*q) := by
      calc
        _ = (g*q)*(k-1)+(g*q) := by rw [hq',mul_assoc]
        _ = (g*q)*((k-1)+1) := by rw [Nat.mul_add,Nat.mul_one]
        _ = _ := by rw [Nat.sub_add_cancel (show 1≤k by omega),Nat.mul_comm]
    exact (hred.add_right j).trans (by rw [hsum]; exact (dvd_mul_right k (g*q)).modEq_zero_nat)
  · refine ⟨0,hk,?_⟩
    have hj' : k∣j := by
      change g∣j at hj
      rwa [he] at hj
    simpa using hj'.modEq_zero_nat

/-- Any requested multiple k|K and any coefficient divisible by gcd(N,k)
are retained by at least one full-chain window. -/
theorem gradedLength_sample (N K C k j : ℕ) (hk : 0<k) (hkK : k∣K) (hK : 0<K)
    (hj : Nat.gcd N k∣j) : ∃ i<K, k∣gradedLength N K C i+j := by
  obtain ⟨i,hi,hres⟩ := gradedResidue_exists N k j hk hj
  have hle : k≤K := Nat.le_of_dvd hK hkK
  exact ⟨i,hi.trans_le hle,Nat.modEq_zero_iff_dvd.mp
    (((gradedLength_mod N K C i k hkK).add_right j).trans hres)⟩

/-- Distinct retained coefficients cannot be mapped to the same exponent,
regardless of which possible residue representatives were selected. -/
theorem gradedLength_window_injective (N K C D i j a b : ℕ) (hN : 0<N)
    (hD : D≤K*C) (ha : a≤D) (hb : b≤D)
    (he : gradedLength N K C i+a=gradedLength N K C j+b) : i=j ∧ a=b := by
  rcases lt_trichotomy i j with hlt|heq|hgt
  · have h := gradedLength_gap N K C i j D hN hD hlt
    omega
  · subst j
    exact ⟨rfl,by omega⟩
  · have h := gradedLength_gap N K C j i D hN hD hgt
    omega

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: ObservationBounds.lean -/

/-! Uniform coefficient lower bounds for the two full observation maps.
The bound is independent of the later path rescaling R≥1. This is an
actual consequence of the injective matrices, not a new Reach axiom.
New source, not yet compiled. -/
noncomputable section
open scoped Matrix BigOperators
namespace PositiveInvariantSubspace.LJW

section Coefficients
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def coeffL1 (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖

theorem coeffL1_nonneg (v : ι → ℂ) : 0≤coeffL1 v :=
  Finset.sum_nonneg (fun i _ => norm_nonneg _)

theorem norm_le_coeffL1 (v : ι → ℂ) : ‖v‖≤coeffL1 v := by
  apply (pi_norm_le_iff_of_nonneg (coeffL1_nonneg v)).mpr
  intro i
  exact Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)

theorem coeffL1_le_card_norm (v : ι → ℂ) : coeffL1 v≤(Fintype.card ι:ℝ)*‖v‖ := by
  calc
    _ ≤ ∑ _i : ι, ‖v‖ := Finset.sum_le_sum (fun i _ => norm_le_pi_norm v i)
    _ = _ := by simp

/-- The input is the actual injective coefficient map. Reuse the standard
finite-dimensional anti-Lipschitz theorem to obtain its positive lower bound. -/
theorem coeffL1_linear_lower (f : (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hf : Function.Injective f) : ∃ c : ℝ, 0<c ∧ ∀ v, c*coeffL1 v≤coeffL1 (f v) := by
  obtain ⟨K,hK,hanti⟩ := (LinearMap.injective_iff_antilipschitz f).mp hf
  have hK' : 0<(K:ℝ) := by exact_mod_cast hK
  let L := ((Fintype.card ι:ℝ)+1)*(K:ℝ)
  have hL : 0<L := by dsimp [L]; positivity
  refine ⟨L⁻¹,inv_pos.mpr hL,?_⟩
  intro v
  have ha : ‖v‖≤(K:ℝ)*‖f v‖ := by simpa using hanti.le_mul_dist v 0
  have hb : coeffL1 v≤L*coeffL1 (f v) := by
    calc
      _ ≤ (Fintype.card ι:ℝ)*‖v‖ := coeffL1_le_card_norm v
      _ ≤ ((Fintype.card ι:ℝ)+1)*‖v‖ := by gcongr; linarith
      _ ≤ ((Fintype.card ι:ℝ)+1)*((K:ℝ)*‖f v‖) := by gcongr
      _ = L*‖f v‖ := by dsimp [L]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_coeffL1 (f v)) hL.le
  calc
    _ ≤ L⁻¹*(L*coeffL1 (f v)) := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hL.le)
    _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hL.ne',one_mul]

/-- With weights of total mass at most one, weighted L¹ never exceeds the
ordinary sum of coefficient magnitudes. -/
theorem rawL1_le_coeffL1 (w : ι → ℝ) (hw : ∀ i, w i≤1) (v : ι → ℂ) : rawL1 w v≤coeffL1 v := by
  unfold rawL1 coeffL1
  apply Finset.sum_le_sum
  intro i _
  simpa using mul_le_mul_of_nonneg_right (hw i) (norm_nonneg (v i))

end Coefficients

section Observation
variable {d : ℕ}

def lastObservation (A : SquareMatrix d) (hd : 0<d) : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) where
  toFun v := fun n => (A^n.val *ᵥ v) ⟨d-1,by omega⟩
  map_add' := by
    intro v u
    funext n
    simp only [Matrix.mulVec_apply_eq_sum,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    funext n
    simp only [Matrix.mulVec_apply_eq_sum,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; ring

def firstObservation (A : SquareMatrix d) (hd : 0<d) : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) where
  toFun v := fun n => ∑ i, v i*(A^n.val) i ⟨0,hd⟩
  map_add' := by
    intro v u
    funext n
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    funext n
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem lastObservation_inj (A : SquareMatrix d) (hd : 0<d)
    (hA : LowerWidth A 1) (hsub : ∀ i j : Fin d, i.val=j.val+1 → A i j≠0) :
    Function.Injective (lastObservation A hd) := by
  intro v u h
  apply sub_eq_zero.mp
  apply last_observation_injective A hd hA hsub
  intro n hn
  have hz : lastObservation A hd (v-u)=0 := by rw [map_sub,h,sub_self]
  exact congrFun hz ⟨n,hn⟩

theorem firstObservation_inj (A : SquareMatrix d) (hd : 0<d)
    (hA : LowerWidth A 1) (hsub : ∀ i j : Fin d, i.val=j.val+1 → A i j≠0) :
    Function.Injective (firstObservation A hd) := by
  intro v u h
  apply sub_eq_zero.mp
  apply first_observation_injective A hd hA hsub
  intro n hn
  have hz : firstObservation A hd (v-u)=0 := by rw [map_sub,h,sub_self]
  exact congrFun hz ⟨n,hn⟩

/-- Rescaling polynomial coefficients by R^j can only increase their L¹ norm
when R≥1. This allows Q to be chosen BEFORE R in the full path argument. -/
theorem coeffL1_rescale (v : Fin d → ℂ) (R : ℝ) (hR : 1≤R) :
    coeffL1 v≤coeffL1 (fun n => ((R:ℂ)^n.val)*v n) := by
  unfold coeffL1
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans hR)]
  have hr : 1≤R^i.val := one_le_pow₀ hR
  simpa using mul_le_mul_of_nonneg_right hr (norm_nonneg (v i))

theorem lastObservation_uniform (A : SquareMatrix d) (hd : 0<d)
    (hA : LowerWidth A 1) (hsub : ∀ i j : Fin d, i.val=j.val+1 → A i j≠0) :
    ∃ c : ℝ, 0<c ∧ ∀ v : Fin d → ℂ, ∀ R : ℝ, 1≤R →
      c*coeffL1 v ≤ coeffL1 (fun n : Fin d => ((R:ℂ)^n.val)*lastObservation A hd v n) := by
  obtain ⟨c,hc,h⟩ := coeffL1_linear_lower (lastObservation A hd) (lastObservation_inj A hd hA hsub)
  exact ⟨c,hc,fun v R hR => (h v).trans (coeffL1_rescale _ R hR)⟩

theorem firstObservation_uniform (A : SquareMatrix d) (hd : 0<d)
    (hA : LowerWidth A 1) (hsub : ∀ i j : Fin d, i.val=j.val+1 → A i j≠0) :
    ∃ c : ℝ, 0<c ∧ ∀ v : Fin d → ℂ, ∀ R : ℝ, 1≤R →
      c*coeffL1 v ≤ coeffL1 (fun n : Fin d => ((R:ℂ)^n.val)*firstObservation A hd v n) := by
  obtain ⟨c,hc,h⟩ := coeffL1_linear_lower (firstObservation A hd) (firstObservation_inj A hd hA hsub)
  exact ⟨c,hc,fun v R hR => (h v).trans (coeffL1_rescale _ R hR)⟩

end Observation
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: ConvolutionLower.lean -/

/-! The positive lower bound for multiplication of bounded-degree polynomials.
The coefficient spheres are compact and polynomial multiplication has no zero
divisors. There is no assumed lower bound on a particular coefficient or phase.
This module is a proof-body draft; it has not been elaborated in this environment. -/
noncomputable section
open scoped BigOperators
open Polynomial
namespace PositiveInvariantSubspace.LJW

/-- A coefficient array, viewed as an ordinary polynomial. -/
def arrayPolynomial {d : ℕ} (f : Fin d → ℂ) : ℂ[X] :=
  ∑ i : Fin d, C (f i) * X ^ i.val

theorem arrayPolynomial_coeff {d : ℕ} (f : Fin d → ℂ) (j : ℕ) :
    (arrayPolynomial f).coeff j = if hj : j < d then f ⟨j,hj⟩ else 0 := by
  classical
  unfold arrayPolynomial
  rw [Polynomial.finsetSum_coeff]
  by_cases hj : j < d
  · rw [dif_pos hj, Finset.sum_eq_single (⟨j,hj⟩ : Fin d)]
    · simp [Polynomial.coeff_C_mul_X_pow]
    · intro i _ hi
      have hval : i.val ≠ j := fun h => hi (Fin.ext h)
      simp [Polynomial.coeff_C_mul_X_pow,hval,Ne.symm hval]
    · simp
  · rw [dif_neg hj]
    apply Finset.sum_eq_zero
    intro i _
    have hval : i.val ≠ j := by omega
    simp [Polynomial.coeff_C_mul_X_pow,hval,Ne.symm hval]

theorem arrayPolynomial_ne_zero {d : ℕ} (f : Fin d → ℂ) (hf : f ≠ 0) :
    arrayPolynomial f ≠ 0 := by
  intro h
  apply hf
  funext i
  have hc := congrArg (fun p : ℂ[X] => p.coeff i.val) h
  simpa [arrayPolynomial_coeff,i.isLt] using hc

/-- Full convolution, with a harmless extra zero slot at the top. -/
def arrayConvolution {d b : ℕ} (f : Fin d → ℂ) (h : Fin b → ℂ) : Fin (d+b) → ℂ :=
  fun j => (arrayPolynomial f * arrayPolynomial h).coeff j.val

theorem arrayConvolution_coeff {d b : ℕ} (f : Fin d → ℂ) (h : Fin b → ℂ) (n : ℕ) :
    (arrayPolynomial f * arrayPolynomial h).coeff n =
      ∑ i : Fin d, ∑ j : Fin b, if i.val+j.val=n then f i*h j else 0 := by
  classical
  unfold arrayPolynomial
  rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (C (f i)*X^i.val)*(C (h j)*X^j.val) = C (f i*h j)*X^(i.val+j.val) by
    rw [map_mul,pow_add]; ring]
  rw [Polynomial.coeff_C_mul_X_pow]
  simp only [eq_comm]

theorem arrayConvolution_outside {d b : ℕ} (f : Fin d → ℂ) (h : Fin b → ℂ)
    (n : ℕ) (hn : d+b ≤ n) : (arrayPolynomial f * arrayPolynomial h).coeff n = 0 := by
  rw [arrayConvolution_coeff]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have hij : i.val+j.val ≠ n := by omega
  simp [hij]

theorem arrayConvolution_ne_zero {d b : ℕ} (f : Fin d → ℂ) (h : Fin b → ℂ)
    (hf : f ≠ 0) (hh : h ≠ 0) : arrayConvolution f h ≠ 0 := by
  intro hz
  have hp : arrayPolynomial f * arrayPolynomial h = 0 := by
    ext n
    by_cases hn : n<d+b
    · have hc := congrFun hz (⟨n,hn⟩ : Fin (d+b))
      simpa [arrayConvolution] using hc
    · rw [arrayConvolution_outside _ _ _ (by omega),Polynomial.coeff_zero]
  exact (mul_ne_zero (arrayPolynomial_ne_zero f hf) (arrayPolynomial_ne_zero h hh)) hp

theorem coeffL1_pos {ι : Type*} [Fintype ι] (f : ι→ℂ) (hf : f≠0) : 0<coeffL1 f := by
  by_contra! hz
  have hs : coeffL1 f=0 := le_antisymm hz (coeffL1_nonneg f)
  apply hf
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => norm_nonneg (f j))).mp hs i (Finset.mem_univ i)
  simpa using h

theorem coeffL1_smul {ι : Type*} [Fintype ι] (c : ℂ) (f : ι→ℂ) :
    coeffL1 (fun i => c*f i) = ‖c‖*coeffL1 f := by
  unfold coeffL1
  simp only [norm_mul,Finset.mul_sum]

theorem arrayConvolution_scale {d b : ℕ} (c e : ℂ) (f : Fin d→ℂ) (h : Fin b→ℂ) :
    arrayConvolution (fun i=>c*f i) (fun j=>e*h j) =
      fun n => (c*e)*arrayConvolution f h n := by
  funext n
  simp only [arrayConvolution,arrayConvolution_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp_all <;> ring

theorem coeffL1_continuous {ι : Type*} [Fintype ι] : Continuous (coeffL1 : (ι→ℂ)→ℝ) := by
  unfold coeffL1
  fun_prop

theorem arrayConvolution_continuous (d b : ℕ) :
    Continuous (fun x : (Fin d→ℂ) × (Fin b→ℂ) => arrayConvolution x.1 x.2) := by
  apply continuous_pi
  intro n
  simp only [arrayConvolution,arrayConvolution_coeff]
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  by_cases he : i.val + j.val = n.val <;> simp only [he, ite_true, ite_false] <;> fun_prop

/-- The constant is chosen once for the two dimensions. It is independent of
R, the coefficients, and the chain weights. This supplies the actual compactness
argument used in the uniform Reach proof. -/
theorem arrayConvolution_uniform_lower (d b : ℕ) : ∃ c : ℝ, 0<c ∧
    ∀ f : Fin d→ℂ, ∀ h : Fin b→ℂ,
      c*coeffL1 f*coeffL1 h ≤ coeffL1 (arrayConvolution f h) := by
  classical
  let E := (Fin d→ℂ) × (Fin b→ℂ)
  let S : Set E := {x | coeffL1 x.1=1 ∧ coeffL1 x.2=1}
  have hclosed : IsClosed S := by
    change IsClosed ({x : E | coeffL1 x.1=1} ∩ {x : E | coeffL1 x.2=1})
    exact (isClosed_eq (coeffL1_continuous.comp continuous_fst) continuous_const).inter
      (isClosed_eq (coeffL1_continuous.comp continuous_snd) continuous_const)
  have hsub : S ⊆ Metric.closedBall (0:E) 1 := by
    intro x hx
    change coeffL1 x.1=1 ∧ coeffL1 x.2=1 at hx
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le (by simpa [hx.1] using norm_le_coeffL1 x.1)
      (by simpa [hx.2] using norm_le_coeffL1 x.2)
  have hcompact : IsCompact S := (isCompact_closedBall (0:E) 1).of_isClosed_subset hclosed hsub
  have hcont : Continuous (fun x : E => coeffL1 (arrayConvolution x.1 x.2)) :=
    coeffL1_continuous.comp (arrayConvolution_continuous d b)
  have hpos : ∀ x ∈ S, 0 < coeffL1 (arrayConvolution x.1 x.2) := by
    intro x hx
    change coeffL1 x.1=1 ∧ coeffL1 x.2=1 at hx
    have h1 : x.1≠0 := by intro hz; simp [hz,coeffL1] at hx
    have h2 : x.2≠0 := by intro hz; simp [hz,coeffL1] at hx
    exact coeffL1_pos _ (arrayConvolution_ne_zero _ _ h1 h2)
  obtain ⟨c,hc,hbound⟩ := hcompact.exists_forall_le' hcont.continuousOn hpos
  refine ⟨c,hc,?_⟩
  intro f h
  by_cases hf : f=0
  · rw [hf]
    have hz : coeffL1 (0 : Fin d→ℂ)=0 := by simp [coeffL1]
    rw [hz,mul_zero,zero_mul]
    exact coeffL1_nonneg _
  by_cases hh : h=0
  · rw [hh]
    have hz : coeffL1 (0 : Fin b→ℂ)=0 := by simp [coeffL1]
    rw [hz,mul_zero]
    exact coeffL1_nonneg _
  have hp := coeffL1_pos f hf
  have hq := coeffL1_pos h hh
  let a : ℂ := ((coeffL1 f)⁻¹:ℝ)
  let e : ℂ := ((coeffL1 h)⁻¹:ℝ)
  have ha : ‖a‖=(coeffL1 f)⁻¹ := by
    dsimp [a]
    rw [Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  have he : ‖e‖=(coeffL1 h)⁻¹ := by
    dsimp [e]
    rw [Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hq.le)]
  have hn : ((fun i=>a*f i),(fun j=>e*h j)) ∈ S := by
    change coeffL1 (fun i=>a*f i)=1 ∧ coeffL1 (fun j=>e*h j)=1
    rw [coeffL1_smul,coeffL1_smul,ha,he,inv_mul_cancel₀ hp.ne',inv_mul_cancel₀ hq.ne']
    exact ⟨rfl,rfl⟩
  have hb := hbound _ hn
  change c≤coeffL1 (arrayConvolution (fun i=>a*f i) (fun j=>e*h j)) at hb
  rw [arrayConvolution_scale,coeffL1_smul,norm_mul,ha,he] at hb
  have hb' := mul_le_mul_of_nonneg_left hb (mul_nonneg hp.le hq.le)
  calc
    c*coeffL1 f*coeffL1 h = (coeffL1 f*coeffL1 h)*c := by ring
    _ ≤ (coeffL1 f*coeffL1 h)*((coeffL1 f)⁻¹*(coeffL1 h)⁻¹*coeffL1 (arrayConvolution f h)) := hb'
    _ = _ := by field_simp [hp.ne',hq.ne']

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: WindowReach.lean -/

/-! Full-chain window filtering. This module constructs the actual retained
indices from the gcd schedule rather than assuming a sampling injection.
It supplies the lower and upper coefficient mass in (4.1) of the written
analytic/formal-series proof, once the full graph decomposition is proved.
No matrix reach assumption is introduced. Uncompiled proof-body draft. -/
noncomputable section
open scoped BigOperators
namespace PositiveInvariantSubspace.LJW

/-- A convolution of factors with complementary residues is supported on
multiples of g. The zero-coefficient case does not require choosing a residue. -/
theorem arrayConvolution_graded {d b g r : ℕ}
    (f : Fin d→ℂ) (h : Fin b→ℂ)
    (hf : ∀ i, f i≠0 → Nat.ModEq g (r+i.val) 0)
    (hh : ∀ j, h j≠0 → Nat.ModEq g j.val r)
    (a : Fin (d+b)) (ha : arrayConvolution f h a≠0) : g∣a.val := by
  by_contra hn
  apply ha
  simp only [arrayConvolution,arrayConvolution_coeff]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  by_cases he : i.val+j.val=a.val
  · by_cases hi : f i=0
    · simp [hi]
    · by_cases hj : h j=0
      · simp [hj]
      · have hc : Nat.ModEq g (i.val+j.val) 0 := by
          have h1 := (hh j hj).add_right i.val
          simpa only [Nat.add_comm j.val i.val] using h1.trans (hf i hi)
        exact False.elim (hn (Nat.modEq_zero_iff_dvd.mp (he ▸ hc)))
  · simp [he]

/-- Coefficient of the sum of all equal-product full-chain windows. -/
def windowCoeff {K D : ℕ} (L : Fin K→ℕ) (F : Fin D→ℂ) (n : ℕ) : ℂ :=
  ∑ i, ∑ a, if L i+a.val=n then F a else 0

theorem windowCoeff_isolated {K D : ℕ} (L : Fin K→ℕ) (F : Fin D→ℂ)
    (hinj : ∀ (i j : Fin K) (a b : Fin D), L i+a.val=L j+b.val → i=j ∧ a=b)
    (i : Fin K) (a : Fin D) : windowCoeff L F (L i+a.val)=F a := by
  classical
  unfold windowCoeff
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      have hn : L i+b.val≠L i+a.val := fun h => hba (hinj i i b a h).2
      exact if_neg hn
    · simp
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro b _
    have hn : L j+b.val≠L i+a.val := fun h => hji (hinj j i b a h).1
    simp [hn]
  · simp

theorem gradedWindow_inj (N K C D : ℕ) (hN : 0<N) (hD : D≤K*C)
    (i j : Fin K) (a b : Fin D)
    (he : gradedLength N K C i.val+a.val=gradedLength N K C j.val+b.val) :
    i=j ∧ a=b := by
  have h := gradedLength_window_injective N K C D i.val j.val a.val b.val hN hD
    (Nat.le_of_lt a.isLt) (Nat.le_of_lt b.isLt) he
  exact ⟨Fin.ext h.1,Fin.ext h.2⟩

/-- The full mass of the active coefficients equals the unfiltered coefficient
norm. No assumption is made that all entries have the compatible residue. -/
def activeCoeffs {D : ℕ} (F : Fin D→ℂ) : Finset (Fin D) := by
  classical
  exact Finset.univ.filter (fun a=>F a≠0)

theorem activeCoeffs_mass {D : ℕ} (F : Fin D→ℂ) :
    (∑ a : ↥(activeCoeffs F), ‖F a.val‖)=coeffL1 F := by
  classical
  rw [Finset.sum_coe_sort (f := fun i => ‖F i‖)]
  unfold activeCoeffs coeffL1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : F a=0 <;> simp [h]

/-- Low-degree and incompatible residue coefficients are omitted. -/
def sampledCoeff {S : ℕ} (k L : ℕ) (Z : Fin S→ℂ) (n : Fin S) : ℂ :=
  if k∣n.val ∧ L≤n.val then Z n else 0

theorem sampledCoeff_mass_le {S : ℕ} (k L : ℕ) (Z : Fin S→ℂ) :
    coeffL1 (sampledCoeff k L Z)≤coeffL1 Z := by
  unfold coeffL1
  apply Finset.sum_le_sum
  intro n _
  unfold sampledCoeff
  split
  · rfl
  · simp

/-- Lower mass of the retained full transfer polynomial, including its proper
path error. The old-block term may be arbitrary in the low-degree region.
The number of windows is the redundant K schedule of GradedChains. -/
theorem gradedWindow_sample_lower (N K C D S k L : ℕ)
    (hN : 0<N) (hK : 0<K) (hk : 0<k) (hkK : k∣K) (hD : D≤K*C)
    (hlo : ∀ i : Fin K, L≤gradedLength N K C i.val)
    (hhi : ∀ i : Fin K, ∀ a : Fin D, gradedLength N K C i.val+a.val<S)
    (F : Fin D→ℂ) (hF : ∀ a, F a≠0 → Nat.gcd N k∣a.val)
    (Z old E : Fin S→ℂ) (A : ℝ) (hA : 0≤A)
    (hold : ∀ n : Fin S, L≤n.val → old n=0)
    (hZ : ∀ n, Z n=old n+(A:ℂ)*windowCoeff (fun i : Fin K=>gradedLength N K C i.val) F n.val+E n) :
    A*coeffL1 F-coeffL1 E≤coeffL1 (sampledCoeff k L Z) := by
  classical
  let I := ↥(activeCoeffs F)
  have hsample (a : I) : ∃ i : Fin K, k∣gradedLength N K C i.val+a.val.val := by
    have hne : F a.val≠0 := (Finset.mem_filter.mp a.property).2
    obtain ⟨i,hi,hdvd⟩ := gradedLength_sample N K C k a.val.val hk hkK hK (hF _ hne)
    exact ⟨⟨i,hi⟩,hdvd⟩
  choose i hi using hsample
  let s : I ↪ Fin S := ⟨fun a=>⟨gradedLength N K C (i a).val+a.val.val,hhi (i a) a.val⟩, by
    intro a b h
    apply Subtype.ext
    exact (gradedWindow_inj N K C D hN hD (i a) (i b) a.val b.val (congrArg Fin.val h)).2⟩
  have hsampleZ (a : I) : sampledCoeff k L Z (s a)=(A:ℂ)*F a.val+sampledCoeff k L E (s a) := by
    have hlow : L≤(s a).val := (hlo (i a)).trans (Nat.le_add_right _ _)
    have htest : k∣(s a).val ∧ L≤(s a).val := ⟨hi a,hlow⟩
    simp only [sampledCoeff,if_pos htest]
    rw [hZ,hold _ hlow,zero_add]
    have hw := windowCoeff_isolated (fun i : Fin K=>gradedLength N K C i.val) F
      (gradedWindow_inj N K C D hN hD) (i a) a.val
    rw [show (s a).val=gradedLength N K C (i a).val+a.val.val from rfl,hw]
  have hb := sampled_l1_lower (fun a : I=>F a.val) (sampledCoeff k L Z) (sampledCoeff k L E) s A hA hsampleZ
  change A*(∑ a : I, ‖F a.val‖)-coeffL1 (sampledCoeff k L E)≤coeffL1 (sampledCoeff k L Z) at hb
  rw [activeCoeffs_mass] at hb
  linarith [sampledCoeff_mass_le k L E]

/-- Upper mass of the full-chain windows. The bound does not assume separation
and is therefore also valid on every subwindow. -/
theorem windowCoeff_mass_le {K D S : ℕ} (L : Fin K→ℕ) (F : Fin D→ℂ) :
    coeffL1 (fun n : Fin S=>windowCoeff L F n.val)≤(K:ℝ)*coeffL1 F := by
  classical
  have hterm (n : Fin S) : ‖windowCoeff L F n.val‖ ≤
      ∑ i : Fin K, ∑ a : Fin D, if L i+a.val=n.val then ‖F a‖ else 0 := by
    unfold windowCoeff
    calc
      _ ≤ ∑ i : Fin K, ‖∑ a : Fin D, if L i+a.val=n.val then F a else 0‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro a _
        split <;> simp_all
  have hone (i : Fin K) (a : Fin D) :
      (∑ n : Fin S, if L i+a.val=n.val then ‖F a‖ else 0)≤‖F a‖ := by
    by_cases h : L i+a.val<S
    · rw [Finset.sum_eq_single (⟨L i+a.val,h⟩ : Fin S)]
      · simp
      · intro n _ hn
        have hne : L i+a.val≠n.val := fun he=>hn (Fin.ext he.symm)
        simp [hne]
      · simp
    · rw [Finset.sum_eq_zero]
      · exact norm_nonneg _
      · intro n _
        have hne : L i+a.val≠n.val := by omega
        simp [hne]
  calc
    coeffL1 (fun n : Fin S=>windowCoeff L F n.val) ≤
        ∑ n : Fin S, ∑ i : Fin K, ∑ a : Fin D, if L i+a.val=n.val then ‖F a‖ else 0 :=
      Finset.sum_le_sum (fun n _=>hterm n)
    _ = ∑ i : Fin K, ∑ a : Fin D, ∑ n : Fin S, if L i+a.val=n.val then ‖F a‖ else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ ≤ ∑ i : Fin K, ∑ a : Fin D, ‖F a‖ := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum (fun a _=>hone i a)
    _ = _ := by simp [coeffL1]

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: PathMass.lean -/

/-! Explicit proper-path mass, including paths from or to internal vertices.
The input arrays F,H contain the old-block observations with their R scaling.
No estimate of the full matrix is replaced by a compression estimate. The
actual identification with all powers of the reindexed graph is still needed.
New proof-body draft, not compiled. -/
noncomputable section
open scoped BigOperators
namespace PositiveInvariantSubspace.LJW

section Mass
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem coeffL1_add_le (f h : ι→ℂ) :
    coeffL1 (fun i=> f i+h i)≤ coeffL1 f+coeffL1 h := by
  unfold coeffL1
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _=> norm_add_le (f i) (h i))

theorem coeffL1_sum_le (f : κ→ι→ℂ) :
    coeffL1 (fun i=>∑ k, f k i)≤∑ k,coeffL1 (f k) := by
  unfold coeffL1
  calc
    _ ≤ ∑ i, ∑ k, ‖f k i‖ := Finset.sum_le_sum (fun i _=> norm_sum_le _ _)
    _ = _ := Finset.sum_comm

end Mass

/-- Translation of a coefficient vector, with no wraparound. -/
def shiftArray {d S : ℕ} (l : ℕ) (f : Fin d→ℂ) : Fin S→ℂ :=
  fun n=>∑ a : Fin d, if l+a.val=n.val then f a else 0

theorem shiftArray_mass_le {d S : ℕ} (l : ℕ) (f : Fin d→ℂ) :
    coeffL1 (shiftArray (S:=S) l f)≤ coeffL1 f := by
  simpa [shiftArray,windowCoeff,Fin.sum_univ_one] using!
    (windowCoeff_mass_le (K:=1) (D:=d) (S:=S) (fun _ : Fin 1=> l) f)

/-- The scalar of an actual contiguous path in the scaled graph. -/
def segmentScalar (Q : ℝ) (H L s t : ℕ) : ℝ :=
  Q^(∑ i ∈ Finset.Ico s t, chainExponent H L i)

theorem segmentScalar_nonneg (Q : ℝ) (hQ : 0≤ Q) (H L s t : ℕ) :
    0≤ segmentScalar Q H L s t := by
  unfold segmentScalar
  positivity

theorem segmentScalar_proper_le (Q : ℝ) (hQ : 1≤ Q) (H L s t : ℕ)
    (hL : 0< L) (hH : L≤ H) (hst : s≤ t) (ht : t≤ L) (hp : s≠0 ∨ t≠L) :
    segmentScalar Q H L s t ≤ Q^H/Q := by
  have hex := proper_chain_exponent H L s t hL hH hst ht hp
  have hQp : 0< Q := lt_of_lt_of_le zero_lt_one hQ
  rw [le_div_iff₀ hQp,segmentScalar,←pow_succ]
  exact pow_le_pow_right₀ hQ (by omega)

/-- Internal vertices, with position counted from the old-block endpoint.
Position zero and position L are not internal. -/
abbrev Internal {K : ℕ} (L : Fin K→ℕ) := Σ i : Fin K, Fin (L i-1)

def internalPos {K : ℕ} {L : Fin K→ℕ} (a : Internal L) : ℕ := a.2.val+1

theorem internalPos_pos {K : ℕ} {L : Fin K→ℕ} (a : Internal L) : 0< internalPos a := by
  unfold internalPos; omega

theorem internalPos_lt {K : ℕ} {L : Fin K→ℕ} (a : Internal L) : internalPos a< L a.1 := by
  have h:=a.2.isLt
  unfold internalPos
  omega

/-- The three families of proper-path terms. Every internal start/stop
is present. `y` denotes the already weighted and conjugated output. -/
def prefixTerms {K d S : ℕ} (L : Fin K→ℕ) (Q : ℝ) (Hmax : ℕ)
    (F : Fin d→ℂ) (y : Internal L→ℂ) (a : Internal L) : Fin S→ℂ :=
  fun n=> y a*(segmentScalar Q Hmax (L a.1) 0 (internalPos a):ℂ)*
    shiftArray (internalPos a) F n

def suffixTerms {K b S : ℕ} (L : Fin K→ℕ) (Q : ℝ) (Hmax : ℕ)
    (G : Fin b→ℂ) (v : Internal L→ℂ) (a : Internal L) : Fin S→ℂ :=
  fun n=> v a*(segmentScalar Q Hmax (L a.1) (internalPos a) (L a.1):ℂ)*
    shiftArray (L a.1-internalPos a) G n

def insideTerms {K S : ℕ} (L : Fin K→ℕ) (Q : ℝ) (Hmax : ℕ)
    (v y : Internal L→ℂ) (a b : Internal L) : Fin S→ℂ :=
  fun n=> if a.1=b.1 ∧ internalPos a≤ internalPos b ∧
      n.val=internalPos b-internalPos a then
    v a*y b*(segmentScalar Q Hmax (L a.1) (internalPos a) (internalPos b):ℂ)
    else 0

/-- All proper path errors are included, with a finite number of coefficients S.
For S equal to the graph dimension there is no truncation of any genuine path. -/
def properError {K d b S : ℕ} (L : Fin K→ℕ) (Q : ℝ) (Hmax : ℕ)
    (F : Fin d→ℂ) (G : Fin b→ℂ) (v y : Internal L→ℂ) : Fin S→ℂ :=
  fun n=>(∑ a,prefixTerms L Q Hmax F y a n)+
    (∑ a,suffixTerms L Q Hmax G v a n)+
    (∑ a,∑ c,insideTerms L Q Hmax v y a c n)

theorem prefixTerms_mass {K d S : ℕ} (L : Fin K→ℕ) (Q : ℝ) (hQ : 1≤ Q)
    (Hmax : ℕ) (hH : ∀ i, L i≤ Hmax) (F : Fin d→ℂ) (y : Internal L→ℂ)
    (a : Internal L) (W : ℝ) (hy : ‖y a‖≤ W) :
    coeffL1 (prefixTerms (S:=S) L Q Hmax F y a)≤ W*(Q^Hmax/Q)*coeffL1 F := by
  have hlt := internalPos_lt a
  have hA := segmentScalar_proper_le Q hQ Hmax (L a.1) 0 (internalPos a)
    (by omega) (hH _) (Nat.zero_le _) hlt.le (Or.inr hlt.ne)
  have hn := segmentScalar_nonneg Q (zero_le_one.trans hQ) Hmax (L a.1) 0 (internalPos a)
  unfold prefixTerms
  rw [coeffL1_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn]
  exact mul_le_mul (mul_le_mul hy hA hn ((norm_nonneg _).trans hy))
    (shiftArray_mass_le _ _) (coeffL1_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans hy) (by positivity))

theorem suffixTerms_mass {K b S : ℕ} (L : Fin K→ℕ) (Q : ℝ) (hQ : 1≤ Q)
    (Hmax : ℕ) (hH : ∀ i, L i≤ Hmax) (G : Fin b→ℂ) (v : Internal L→ℂ)
    (a : Internal L) (V : ℝ) (hv : ‖v a‖≤ V) :
    coeffL1 (suffixTerms (S:=S) L Q Hmax G v a)≤ V*(Q^Hmax/Q)*coeffL1 G := by
  have hlt := internalPos_lt a
  have hA := segmentScalar_proper_le Q hQ Hmax (L a.1) (internalPos a) (L a.1)
    (by omega) (hH _) hlt.le le_rfl (Or.inl (internalPos_pos a).ne')
  have hn := segmentScalar_nonneg Q (zero_le_one.trans hQ) Hmax (L a.1) (internalPos a) (L a.1)
  unfold suffixTerms
  rw [coeffL1_smul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn]
  exact mul_le_mul (mul_le_mul hv hA hn ((norm_nonneg _).trans hv))
    (shiftArray_mass_le _ _) (coeffL1_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans hv) (by positivity))

theorem singleCoeff_mass_le (S l : ℕ) (z : ℂ) :
    coeffL1 (fun n : Fin S=> if n.val=l then z else 0)≤‖z‖ := by
  classical
  unfold coeffL1
  by_cases hl : l< S
  · rw [Finset.sum_eq_single (⟨l,hl⟩ : Fin S)]
    · simp
    · intro n _ hn
      have hne : n.val≠l := fun he=> hn (Fin.ext he)
      simp [hne]
    · simp
  · rw [Finset.sum_eq_zero]
    · exact norm_nonneg _
    · intro n _
      have hn : n.val≠l := by omega
      simp [hn]

theorem insideTerms_mass {K S : ℕ} (L : Fin K→ℕ) (Q : ℝ) (hQ : 1≤ Q)
    (Hmax : ℕ) (hH : ∀ i, L i≤ Hmax) (v y : Internal L→ℂ)
    (a b : Internal L) (V W : ℝ) (hV : 0≤ V) (hW : 0≤ W)
    (hv : ‖v a‖≤ V) (hy : ‖y b‖≤ W) :
    coeffL1 (insideTerms (S:=S) L Q Hmax v y a b)≤ V*W*(Q^Hmax/Q) := by
  classical
  by_cases hab : a.1=b.1 ∧ internalPos a≤ internalPos b
  · have hlt : internalPos b< L a.1 := by rw [hab.1]; exact internalPos_lt b
    have hA := segmentScalar_proper_le Q hQ Hmax (L a.1) (internalPos a) (internalPos b)
      (by omega) (hH _) hab.2 hlt.le (Or.inl (internalPos_pos a).ne')
    have hn := segmentScalar_nonneg Q (zero_le_one.trans hQ) Hmax (L a.1) (internalPos a) (internalPos b)
    calc
      _ ≤ ‖v a*y b*(segmentScalar Q Hmax (L a.1) (internalPos a) (internalPos b):ℂ)‖ := by
        unfold insideTerms
        simpa [hab.1,hab.2] using! singleCoeff_mass_le S (internalPos b-internalPos a)
          (v a*y b*(segmentScalar Q Hmax (L a.1) (internalPos a) (internalPos b):ℂ))
      _ ≤ _ := by
        rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn]
        exact mul_le_mul (mul_le_mul hv hy (norm_nonneg _) hV) hA hn (mul_nonneg hV hW)
  · have hz : insideTerms (S:=S) L Q Hmax v y a b=0 := by
      funext n
      unfold insideTerms
      have hn : ¬(a.1=b.1 ∧ internalPos a≤ internalPos b ∧ n.val=internalPos b-internalPos a) :=
        fun h=> hab ⟨h.1,h.2.1⟩
      simp [hn]
    rw [hz]
    simp only [coeffL1,Pi.zero_apply,norm_zero,Finset.sum_const_zero]
    positivity

/-- Uniform full proper-path estimate, with actual internal vertex count J.
It includes length-zero internal paths, not only paths from the initial t
block to the companion block. -/
theorem properError_mass {K d b S : ℕ} (L : Fin K→ℕ) (Q : ℝ) (hQ : 1≤ Q)
    (Hmax : ℕ) (hH : ∀ i,L i≤ Hmax) (F : Fin d→ℂ) (G : Fin b→ℂ)
    (v y : Internal L→ℂ) (V W : ℝ) (hV : 0≤ V) (hW : 0≤ W)
    (hv : ∀ a,‖v a‖≤ V) (hy : ∀ a,‖y a‖≤ W) :
    coeffL1 (properError (S:=S) L Q Hmax F G v y)≤
      (Q^Hmax/Q)*((Fintype.card (Internal L):ℝ)*W*coeffL1 F+
        (Fintype.card (Internal L):ℝ)*V*coeffL1 G+
        (Fintype.card (Internal L):ℝ)^2*V*W) := by
  classical
  let J : ℝ := Fintype.card (Internal L)
  let A : ℝ := Q^Hmax/Q
  let P : Internal L→Fin S→ℂ := prefixTerms L Q Hmax F y
  let U : Internal L→Fin S→ℂ := suffixTerms L Q Hmax G v
  let I : Internal L→Internal L→Fin S→ℂ := insideTerms L Q Hmax v y
  have hp : coeffL1 (fun n=>∑ a,P a n)≤ J*(W*A*coeffL1 F) := by
    refine (coeffL1_sum_le P).trans ?_
    calc
      _ ≤ ∑ _a : Internal L, W*A*coeffL1 F := Finset.sum_le_sum (fun a _=>
        prefixTerms_mass L Q hQ Hmax hH F y a W (hy a))
      _ = _ := by simp [J]
  have hu : coeffL1 (fun n=>∑ a,U a n)≤ J*(V*A*coeffL1 G) := by
    refine (coeffL1_sum_le U).trans ?_
    calc
      _ ≤ ∑ _a : Internal L,V*A*coeffL1 G := Finset.sum_le_sum (fun a _=>
        suffixTerms_mass L Q hQ Hmax hH G v a V (hv a))
      _ = _ := by simp [J]
  have hi : coeffL1 (fun n=>∑ a,∑ c,I a c n)≤ J*(J*(V*W*A)) := by
    refine (coeffL1_sum_le (fun a : Internal L=> fun n : Fin S=>∑ c,I a c n)).trans ?_
    calc
      _ ≤ ∑ _a : Internal L,J*(V*W*A) := by
        apply Finset.sum_le_sum
        intro a _
        refine (coeffL1_sum_le (I a)).trans ?_
        calc
          _ ≤ ∑ _c : Internal L,V*W*A := Finset.sum_le_sum (fun c _=>
            insideTerms_mass L Q hQ Hmax hH v y a c V W hV hW (hv a) (hy c))
          _ = _ := by simp [J]
      _ = _ := by simp [J]
  change coeffL1 (fun n : Fin S=>(∑ a,P a n)+(∑ a,U a n)+(∑ a,∑ c,I a c n))≤
    A*(J*W*coeffL1 F+J*V*coeffL1 G+J^2*V*W)
  calc
    _ ≤ coeffL1 (fun n=>(∑ a,P a n)+(∑ a,U a n)) + coeffL1 (fun n=>∑ a,∑ c,I a c n) := coeffL1_add_le _ _
    _ ≤ (coeffL1 (fun n=>∑ a,P a n)+coeffL1 (fun n=>∑ a,U a n))+J*(J*(V*W*A)) :=
      add_le_add (coeffL1_add_le _ _) hi
    _ ≤ (J*(W*A*coeffL1 F)+J*(V*A*coeffL1 G))+J*(J*(V*W*A)) := by gcongr
    _ = _ := by ring

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: ChainResponse.lean -/

/-! Exact inhomogeneous solution of each real chain. Unlike the homogeneous
formula in ChainCore, this keeps every internal input. The exit has zero new
input, and all its internal suffixes survive. This is the algebraic bridge
from the coordinate recurrences of the separator to the proper error arrays.
Uncompiled source. -/
noncomputable section
open scoped BigOperators
open Polynomial
namespace PositiveInvariantSubspace.LJW

section Recurrence
variable {R : Type*} [CommRing R]

def intervalProduct (w : ℕ→R) (s t : ℕ) : R := ∏ i ∈ Finset.Ico s t, w i

theorem intervalProduct_self (w : ℕ→R) (t : ℕ) : intervalProduct w t t=1 := by
  simp [intervalProduct]

theorem intervalProduct_succ (w : ℕ→R) (s t : ℕ) (hst : s≤ t) :
    intervalProduct w s (t+1)=intervalProduct w s t*w t := by
  classical
  have he : Finset.Ico s (t+1)=insert t (Finset.Ico s t) := by
    ext i
    simp only [Finset.mem_Ico,Finset.mem_insert]
    omega
  have hn : t∉Finset.Ico s t := by simp
  unfold intervalProduct
  rw [he,Finset.prod_insert hn,mul_comm]

theorem chainState_exact (u w : ℕ→R) (a : R) (n : ℕ) :
    chainState u w a n = intervalProduct w 0 n*a+
      ∑ j ∈ Finset.range n, intervalProduct w (j+1) n*u j := by
  induction n with
  | zero => simp [chainState,intervalProduct]
  | succ n ih =>
    rw [chainState,ih,Finset.sum_range_succ,intervalProduct_self,one_mul,
      intervalProduct_succ w 0 n (Nat.zero_le _)]
    have hs : (∑ j ∈ Finset.range n, intervalProduct w (j+1) (n+1)*u j) =
        w n*(∑ j ∈ Finset.range n, intervalProduct w (j+1) n*u j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [intervalProduct_succ w (j+1) n (by have := Finset.mem_range.mp hj; omega)]
      ring
    rw [hs]
    ring

/-- The same recurrence with a fixed finite array of internal inputs.
Padding the input at the terminal position by zero is exact. -/
def paddedChainInput (L : ℕ) (v : Fin (L-1)→R) (j : ℕ) : R :=
  if hj : j< L-1 then v ⟨j,hj⟩ else 0

theorem paddedChain_sum (L n : ℕ) (hL : 0< L) (hn : n≤ L)
    (v : Fin (L-1)→R) (w : ℕ→R) :
    (∑ j ∈ Finset.range n, intervalProduct w (j+1) n*paddedChainInput L v j)=
    ∑ j : Fin (L-1), if j.val+1≤ n then intervalProduct w (j.val+1) n*v j else 0 := by
  classical
  let f : ℕ→R := fun j=> intervalProduct w (j+1) n*paddedChainInput L v j
  have hf : Finset.range n=(Finset.range L).filter (fun j=> j< n) := by
    ext j
    simp only [Finset.mem_range,Finset.mem_filter]
    omega
  change (∑ j ∈ Finset.range n, f j)=_
  rw [hf,Finset.sum_filter]
  have hEq : L-1+1=L := by omega
  have hrange : Finset.range L=Finset.range (L-1+1) := congrArg Finset.range hEq.symm
  rw [hrange,Finset.sum_range_succ]
  have hz : f (L-1)=0 := by simp [f,paddedChainInput]
  simp only [hz,ite_self,add_zero]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val< L-1 := j.isLt
  have he : j.val< n ↔ j.val+1≤ n := by omega
  by_cases h : j.val < n
  · rw [if_pos h, if_pos (he.mp h)]
    simp [f,paddedChainInput,hj]
  · rw [if_neg h, if_neg (mt he.mpr h)]

theorem chainState_internal_exact (L n : ℕ) (hL : 0< L) (hn : n≤ L)
    (v : Fin (L-1)→R) (w : ℕ→R) (a : R) :
    chainState (paddedChainInput L v) w a n=
      intervalProduct w 0 n*a+
      ∑ j : Fin (L-1), if j.val+1≤ n then intervalProduct w (j.val+1) n*v j else 0 := by
  rw [chainState_exact,paddedChain_sum L n hL hn]

end Recurrence

/-- Actual scaled polynomial of every segment. -/
def segmentPolynomial (Q : ℝ) (H L s t : ℕ) : ℂ[X] :=
  C (segmentScalar Q H L s t:ℂ)*X^(t-s)

def chainEdgePolynomial (Q : ℝ) (H L j : ℕ) : ℂ[X] :=
  C ((Q^chainExponent H L j:ℝ):ℂ)*X

theorem intervalProduct_chainEdge (Q : ℝ) (H L s t : ℕ) :
    intervalProduct (chainEdgePolynomial Q H L) s t = segmentPolynomial Q H L s t := by
  classical
  unfold intervalProduct segmentPolynomial chainEdgePolynomial segmentScalar
  rw [Finset.prod_mul_distrib,Finset.prod_const,Nat.card_Ico]
  congr 1
  have hp (a : Finset ℕ) : (∏ i ∈ a, C ((Q^chainExponent H L i:ℝ):ℂ))=
      C ((Q^(∑ i ∈ a,chainExponent H L i):ℝ):ℂ) := by
    induction a using Finset.induction_on with
    | empty => simp
    | @insert i a hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,pow_add,Complex.ofReal_mul,map_mul]
  exact hp _

theorem segmentPolynomial_full (Q : ℝ) (H L : ℕ) (hL : 0< L) (hH : L≤ H) :
    segmentPolynomial Q H L 0 L=C ((Q^H:ℝ):ℂ)*X^L := by
  have hi : Finset.Ico 0 L=Finset.range L := by ext i; simp
  simp only [segmentPolynomial,segmentScalar,hi,Nat.sub_zero,chain_total_exponent H L hL hH]

/-- Inhomogeneous path response as a polynomial, valid for every test input.
Here A is the entire old-block transfer F, not just its constant coefficient. -/
theorem chainPolynomial_response (Q : ℝ) (H L n : ℕ) (hL : 0< L) (hn : n≤ L)
    (v : Fin (L-1)→ℂ) (A : ℂ[X]) :
    chainState (paddedChainInput L (fun j=> C (v j))) (chainEdgePolynomial Q H L) A n =
    segmentPolynomial Q H L 0 n*A+
    ∑ j : Fin (L-1), if j.val+1≤ n then segmentPolynomial Q H L (j.val+1) n*C (v j) else 0 := by
  rw [chainState_internal_exact L n hL hn]
  simp only [intervalProduct_chainEdge]

/-- The exit is the sum of the complete old-to-new path and all internal
suffixes. Nothing is discarded by restricting to the old coordinates. -/
theorem chainPolynomial_exit (Q : ℝ) (H L : ℕ) (hL : 0< L) (hH : L≤ H)
    (v : Fin (L-1)→ℂ) (A : ℂ[X]) :
    chainState (paddedChainInput L (fun j=> C (v j))) (chainEdgePolynomial Q H L) A L =
    (C ((Q^H:ℝ):ℂ)*X^L)*A+
    ∑ j : Fin (L-1), segmentPolynomial Q H L (j.val+1) L*C (v j) := by
  rw [chainPolynomial_response Q H L L hL le_rfl,segmentPolynomial_full Q H L hL hH]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val+1≤ L := by have := j.isLt; omega
  simp [hj]

/-- Shift a polynomial represented by a bounded coefficient array. This is
exactly the shiftArray used to count every internal prefix and suffix. -/
theorem coeff_segment_array {d S : ℕ} (Q : ℝ) (H L s t : ℕ)
    (f : Fin d→ℂ) (n : Fin S) :
    (segmentPolynomial Q H L s t*arrayPolynomial f).coeff n.val =
    (segmentScalar Q H L s t:ℂ)*shiftArray (t-s) f n := by
  unfold segmentPolynomial arrayPolynomial shiftArray
  rw [Finset.mul_sum,Polynomial.finsetSum_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show (C (segmentScalar Q H L s t:ℂ)*X^(t-s))*(C (f j)*X^j.val)=
      C ((segmentScalar Q H L s t:ℂ)*f j)*X^(t-s+j.val) by rw [map_mul,pow_add]; ring]
  rw [Polynomial.coeff_C_mul_X_pow]
  simp [eq_comm]

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: ReachBudget.lean -/

/-! Combine the actual proper-path masses with the uniform coefficient
lower bound. This is the parameter choice BEFORE the physical scaling R.
The full graph transfer identification is a separate mathematical obligation.
New proof-body draft; no compiler run. -/
noncomputable section
open scoped BigOperators
namespace PositiveInvariantSubspace.LJW

/-- A scalar budget independent of the later rescaling of either factor. -/
def reachQ (c cf ch J V W : ℝ) : ℝ :=
  max 2 (2/c*(J*W/ch+J*V/cf+J^2*V*W/(cf*ch)))

theorem reachQ_ge_one (c cf ch J V W : ℝ) : 1≤ reachQ c cf ch J V W := by
  exact (show (1:ℝ)≤2 by norm_num).trans (le_max_left _ _)

/-- The exact scalar calculation used to absorb all proper paths. No upper
bound on the possibly very large rescaled coefficient norms f,h is needed. -/
theorem reachQ_absorbs (c cf ch J V W f h M A : ℝ)
    (hc : 0< c) (hcf : 0< cf) (hch : 0< ch) (hJ : 0≤ J)
    (hV : 0≤ V) (hW : 0≤ W) (hf : cf≤ f) (hh : ch≤ h)
    (hM : c*f*h≤ M) (hA : 0≤ A) :
    (A/reachQ c cf ch J V W)*(J*W*f+J*V*h+J^2*V*W)≤ A*M/2 := by
  let P := J*W/ch+J*V/cf+J^2*V*W/(cf*ch)
  let Q := reachQ c cf ch J V W
  have hfn : 0≤ f := hcf.le.trans hf
  have hhn : 0≤ h := hch.le.trans hh
  have hP : 0≤ P := by dsimp [P]; positivity
  have hQ : 0< Q := lt_of_lt_of_le zero_lt_one (reachQ_ge_one c cf ch J V W)
  have hq : 2*P≤ Q*c := by
    have he : 2/c*P≤ Q := le_max_right _ _
    have h := mul_le_mul_of_nonneg_right he hc.le
    calc
      2*P = (2/c*P)*c := by field_simp
      _ ≤ _ := h
  have h1 : J*W*f≤(J*W/ch)*(f*h) := by
    calc
      _ = (J*W/ch)*(f*ch) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hfn) (by positivity)
  have h2 : J*V*h≤(J*V/cf)*(f*h) := by
    calc
      _ = (J*V/cf)*(cf*h) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hhn) (by positivity)
  have h3 : J^2*V*W≤(J^2*V*W/(cf*ch))*(f*h) := by
    calc
      _ = (J^2*V*W/(cf*ch))*(cf*ch) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hf hh hch.le hfn) (by positivity)
  have hb : J*W*f+J*V*h+J^2*V*W≤ P*(f*h) := by
    dsimp [P]
    rw [add_mul,add_mul]
    exact add_le_add (add_le_add h1 h2) h3
  have hm : 0≤ M := (by positivity : 0≤ c*f*h).trans hM
  have hq2 : P*(f*h)≤ Q*M/2 := by
    have h4 := mul_le_mul_of_nonneg_right hq (mul_nonneg hfn hhn)
    have h5 := mul_le_mul_of_nonneg_left hM hQ.le
    linarith only [h4,h5,show (2*P)*(f*h)=2*(P*(f*h)) by ring,
      show (Q*c)*(f*h)=Q*(c*f*h) by ring]
  calc
    _ ≤ (A/Q)*(Q*M/2) := mul_le_mul_of_nonneg_left (hb.trans hq2) (div_nonneg hA hQ.le)
    _ = _ := by field_simp

/-- The true proper path formula now meets the uniform half-mass budget
with a single Q, simultaneously for every F,H satisfying the observation
lower bounds. This is stronger than a bound on a particular computed pair. -/
theorem properError_half {K d b S : ℕ} (L : Fin K→ℕ) (Hmax : ℕ)
    (hH : ∀ i,L i≤ Hmax) (c cf ch V W : ℝ)
    (hc : 0< c) (hcf : 0< cf) (hch : 0< ch) (hV : 0≤ V) (hW : 0≤ W)
    (F : Fin d→ℂ) (G : Fin b→ℂ) (v y : Internal L→ℂ)
    (hf : cf≤ coeffL1 F) (hg : ch≤ coeffL1 G)
    (hconv : c*coeffL1 F*coeffL1 G≤ coeffL1 (arrayConvolution F G))
    (hv : ∀ a,‖v a‖≤ V) (hy : ∀ a,‖y a‖≤ W) :
    let Q := reachQ c cf ch (Fintype.card (Internal L):ℝ) V W
    coeffL1 (properError (S:=S) L Q Hmax F G v y)≤
      Q^Hmax*coeffL1 (arrayConvolution F G)/2 := by
  dsimp only
  let J : ℝ := Fintype.card (Internal L)
  let Q := reachQ c cf ch J V W
  have hQ := reachQ_ge_one c cf ch J V W
  refine (properError_mass L Q hQ Hmax hH F G v y V W hV hW hv hy).trans ?_
  exact reachQ_absorbs c cf ch J V W (coeffL1 F) (coeffL1 G)
    (coeffL1 (arrayConvolution F G)) (Q^Hmax) hc hcf hch (by positivity)
    hV hW hf hg hconv (by positivity)

/-- Mask only by the high window, not by any residue. -/
def highCoeff {S : ℕ} (L : ℕ) (Z : Fin S→ℂ) : Fin S→ℂ :=
  fun n=> if L≤ n.val then Z n else 0

theorem highCoeff_mass_le {S : ℕ} (L : ℕ) (Z : Fin S→ℂ) :
    coeffL1 (highCoeff L Z)≤ coeffL1 Z := by
  unfold coeffL1
  apply Finset.sum_le_sum
  intro n _
  unfold highCoeff
  split
  · rfl
  · simp

/-- Upper mass of all high coefficients, including those not retained by k.
The old blocks disappear exactly; this is what is needed for the nonlinear
jet perturbation, which can involve unretained high coefficients. -/
theorem window_high_upper {K D S : ℕ} (L : Fin K→ℕ) (Lmin : ℕ)
    (F : Fin D→ℂ) (Z old E : Fin S→ℂ) (A : ℝ) (hA : 0≤ A)
    (hold : ∀ n : Fin S,Lmin≤ n.val → old n=0)
    (hZ : ∀ n,Z n=old n+(A:ℂ)*windowCoeff L F n.val+E n) :
    coeffL1 (highCoeff Lmin Z)≤ A*(K:ℝ)*coeffL1 F+coeffL1 E := by
  have h1 : highCoeff Lmin Z=(fun n => (A:ℂ)*highCoeff Lmin (fun j : Fin S=> windowCoeff L F j.val) n + highCoeff Lmin E n) := by
    funext n
    by_cases h : Lmin≤ n.val
    · simp [highCoeff,h,hZ,hold n h]
    · simp [highCoeff,h]
  rw [h1]
  refine (coeffL1_add_le _ _).trans ?_
  rw [coeffL1_smul,Complex.norm_real,Real.norm_of_nonneg hA]
  have hw := (highCoeff_mass_le Lmin (fun j : Fin S=> windowCoeff L F j.val)).trans
    (windowCoeff_mass_le (S:=S) L F)
  have he := highCoeff_mass_le Lmin E
  calc
    _ ≤ A*((K:ℝ)*coeffL1 F)+coeffL1 E := add_le_add (mul_le_mul_of_nonneg_left hw hA) he
    _ = _ := by ring

/-- Joint lower and upper estimates with the correct K (redundant chain
count) in the upper bound. These are exactly the two claims used in (4.1).
Here hZ is the remaining graph-to-transfer equality; it is not asserted
without constructing the graph. -/
theorem gradedWindow_two_bounds (N K C D S k L : ℕ)
    (hN : 0< N) (hK : 0< K) (hk : 0< k) (hkK : k∣K) (hD : D≤ K*C)
    (hlo : ∀ i : Fin K,L≤ gradedLength N K C i.val)
    (hhi : ∀ i : Fin K,∀ a : Fin D,gradedLength N K C i.val+a.val< S)
    (F : Fin D→ℂ) (hF : ∀ a,F a≠0 → Nat.gcd N k∣a.val)
    (Z old E : Fin S→ℂ) (A : ℝ) (hA : 0≤ A)
    (hold : ∀ n : Fin S,L≤ n.val → old n=0)
    (hZ : ∀ n,Z n=old n+(A:ℂ)*windowCoeff (fun i : Fin K=> gradedLength N K C i.val) F n.val+E n)
    (hE : coeffL1 E≤ A*coeffL1 F/2) :
    A*coeffL1 F/2≤ coeffL1 (sampledCoeff k L Z) ∧
    coeffL1 (highCoeff L Z)≤ A*((K:ℝ)+1/2)*coeffL1 F := by
  constructor
  · have h := gradedWindow_sample_lower N K C D S k L hN hK hk hkK hD hlo hhi F hF Z old E A hA hold hZ
    linarith
  · have h := window_high_upper (fun i : Fin K=> gradedLength N K C i.val) L F Z old E A hA hold hZ
    linarith only [h,hE,show A*((K:ℝ)+1/2)*coeffL1 F=A*(K:ℝ)*coeffL1 F+A*coeffL1 F/2 by ring]

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: GraphResolvent.lean -/

/-! Polynomial resolvents by coefficient recursion. A polynomial solution of
`Y = C(v) + X A Y` has coefficients equal to the powers of the actual matrix A.
There is no compression, nor an assumption that the polynomial solution is
already a matrix-power generating function. Uncompiled proof-body source. -/
noncomputable section
open Polynomial
open scoped Matrix BigOperators
namespace PositiveInvariantSubspace.LJW

section Rows
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

def polyRow (a : ι → ℂ) (f : ι → ℂ[X]) : ℂ[X] := ∑ j, C (a j) * f j

theorem polyRow_zero (f : ι → ℂ[X]) : polyRow (fun _ => 0) f = 0 := by
  simp [polyRow]

theorem polyRow_add (a b : ι → ℂ) (f : ι → ℂ[X]) :
    polyRow (fun j => a j + b j) f = polyRow a f + polyRow b f := by
  simp [polyRow, add_mul, Finset.sum_add_distrib]

theorem polyRow_sum [Fintype κ] (a : κ → ι → ℂ) (f : ι → ℂ[X]) :
    polyRow (fun j => ∑ i, a i j) f = ∑ i, polyRow (a i) f := by
  simp only [polyRow, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

def pointRow (j : ι) (c : ℂ) : ι → ℂ := fun l => if l=j then c else 0

theorem polyRow_point (j : ι) (c : ℂ) (f : ι → ℂ[X]) :
    polyRow (pointRow j c) f = C c * f j := by
  classical
  unfold polyRow
  rw [Finset.sum_eq_single j]
  · simp [pointRow]
  · intro b _ hb
    simp [pointRow,hb]
  · simp

theorem polyRow_add_input (a : ι → ℂ) (f g : ι → ℂ[X]) :
    polyRow a (fun j => f j+g j)=polyRow a f+polyRow a g := by
  simp [polyRow,mul_add,Finset.sum_add_distrib]

theorem polyRow_mul_input (a : ι → ℂ) (c : ℂ[X]) (f : ι → ℂ[X]) :
    polyRow a (fun j=> c*f j)=c*polyRow a f := by
  unfold polyRow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem polyRow_coeff (a : ι → ℂ) (f : ι → ℂ[X]) (n : ℕ) :
    (polyRow a f).coeff n=∑ j,a j*(f j).coeff n := by
  simp [polyRow,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul]

end Rows

section Resolvent
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def zAction (A : Matrix ι ι ℂ) (f : ι → ℂ[X]) (i : ι) : ℂ[X] :=
  X * polyRow (A i) f

theorem zAction_coeff_zero (A : Matrix ι ι ℂ) (f : ι → ℂ[X]) (i : ι) :
    (zAction A f i).coeff 0=0 := by
  simp [zAction,Polynomial.coeff_X_mul_zero]

theorem zAction_coeff_succ (A : Matrix ι ι ℂ) (f : ι → ℂ[X]) (i : ι) (n : ℕ) :
    (zAction A f i).coeff (n+1)=∑ j,A i j*(f j).coeff n := by
  rw [zAction,Polynomial.coeff_X_mul,polyRow_coeff]

theorem zAction_add_input (A : Matrix ι ι ℂ) (f g : ι → ℂ[X]) (i : ι) :
    zAction A (fun j=> f j+g j) i=zAction A f i+zAction A g i := by
  rw [zAction,polyRow_add_input,mul_add,zAction,zAction]

theorem zAction_mul_input (A : Matrix ι ι ℂ) (c : ℂ[X]) (f : ι → ℂ[X]) (i : ι) :
    zAction A (fun j=> c*f j) i=c*zAction A f i := by
  rw [zAction,polyRow_mul_input,zAction]
  ring

/-- A finite generating function of ordinary matrix powers. -/
def powerResponse (A : Matrix ι ι ℂ) (D : ℕ) (v : ι → ℂ) (i : ι) : ℂ[X] :=
  arrayPolynomial (fun n : Fin D => (A^n.val *ᵥ v) i)

theorem pow_zero_of_le (A : Matrix ι ι ℂ) (D n : ℕ) (h : A^D=0) (hn : D≤ n) :
    A^n=0 := by
  rw [←Nat.add_sub_of_le hn,pow_add,h,zero_mul]

theorem powerResponse_coeff (A : Matrix ι ι ℂ) (D : ℕ) (h : A^D=0)
    (v : ι → ℂ) (i : ι) (n : ℕ) :
    (powerResponse A D v i).coeff n=(A^n *ᵥ v) i := by
  rw [powerResponse,arrayPolynomial_coeff]
  by_cases hn : n< D
  · simp [hn]
  · simp [hn,pow_zero_of_le A D n h (by omega)]

theorem powerResponse_equation (A : Matrix ι ι ℂ) (D : ℕ) (h : A^D=0)
    (v : ι → ℂ) (i : ι) :
    powerResponse A D v i=C (v i)+zAction A (powerResponse A D v) i := by
  ext n
  cases n with
  | zero => simp [powerResponse_coeff A D h,zAction_coeff_zero]
  | succ n =>
    simp only [Polynomial.coeff_add,Polynomial.coeff_C,Nat.succ_ne_zero,if_false,
      zero_add,zAction_coeff_succ,powerResponse_coeff A D h]
    rw [pow_succ',←Matrix.mulVec_mulVec,Matrix.mulVec_apply_eq_sum]

/-- No nilpotence or uniqueness hypothesis is imposed on Y. The recurrence
itself determines every coefficient by induction, for any actual matrix. -/
theorem response_coeff_of_equation (A : Matrix ι ι ℂ) (v : ι → ℂ) (Y : ι → ℂ[X])
    (hY : ∀ i,Y i=C (v i)+zAction A Y i) (n : ℕ) :
    ∀ i,(Y i).coeff n=(A^n *ᵥ v) i := by
  induction n with
  | zero =>
    intro i
    rw [hY i]
    simp [zAction_coeff_zero]
  | succ n ih =>
    intro i
    rw [hY i]
    simp only [Polynomial.coeff_add,Polynomial.coeff_C,Nat.succ_ne_zero,if_false,
      zero_add,zAction_coeff_succ,ih]
    rw [pow_succ',←Matrix.mulVec_mulVec,Matrix.mulVec_apply_eq_sum]

theorem response_unique (A : Matrix ι ι ℂ) (v : ι → ℂ) (Y Z : ι → ℂ[X])
    (hY : ∀ i,Y i=C (v i)+zAction A Y i) (hZ : ∀ i,Z i=C (v i)+zAction A Z i) : Y=Z := by
  funext i
  ext n
  rw [response_coeff_of_equation A v Y hY n i,response_coeff_of_equation A v Z hZ n i]

/-- The scalar transfer is exactly the full bilinear observation of every
power. For the Hermitian pairing the conjugated, weighted output is supplied
as y; no auxiliary coordinate is removed. -/
theorem scalarResponse_coeff (A : Matrix ι ι ℂ) (v y : ι → ℂ) (Y : ι → ℂ[X])
    (hY : ∀ i,Y i=C (v i)+zAction A Y i) (n : ℕ) :
    (polyRow y Y).coeff n=∑ i,y i*(A^n *ᵥ v) i := by
  rw [polyRow_coeff]
  simp only [response_coeff_of_equation A v Y hY n]

end Resolvent
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: JetReachBudget.lean -/

/-! Nonlinear jet Reach: the triangular change of high-degree observations
has an error bounded by all high coefficients (including unsampled indices).
No convergence of a formal power series at a scalar is used here.
New proof-body draft, not compiled. -/
noncomputable section
open scoped BigOperators
namespace PositiveInvariantSubspace.LJW

/-- Upper triangular perturbation of the scaled samples. c(n,j) stands for
the coefficient of z^(j-n) in u(z)^(n/k). All indices are finite. -/
def jetCorrection {S : ℕ} (R : ℝ) (c : Fin S→Fin S→ℂ) (Z : Fin S→ℂ) (n : Fin S) : ℂ :=
  ∑ j : Fin S, if n.val< j.val then c n j*((1/R^(j.val-n.val):ℝ):ℂ)*Z j else 0

theorem inv_pow_shift_le (R : ℝ) (hR : 1≤ R) (n : ℕ) (hn : 0< n) :
    1/R^n≤1/R := by
  have hp : R≤ R^n := by
    simpa only [pow_one] using pow_le_pow_right₀ hR (show 1≤ n by omega)
  exact one_div_le_one_div_of_le (lt_of_lt_of_le zero_lt_one hR) hp

theorem jetCorrection_point_bound {S : ℕ} (L : ℕ) (R C : ℝ) (hR : 1≤ R) (hC : 0≤ C)
    (c : Fin S→Fin S→ℂ) (hc : ∀ n j,‖c n j‖≤ C) (Z : Fin S→ℂ)
    (n : Fin S) (hn : L≤ n.val) :
    ‖jetCorrection R c Z n‖≤(C/R)*coeffL1 (highCoeff L Z) := by
  have hRp : 0< R := lt_of_lt_of_le zero_lt_one hR
  unfold jetCorrection
  calc
    _ ≤ ∑ j : Fin S, ‖if n.val< j.val then c n j*((1/R^(j.val-n.val):ℝ):ℂ)*Z j else 0‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin S, (C/R)*‖highCoeff L Z j‖ := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : n.val< j.val
      · have hh : L≤ j.val := by omega
        have hpow := inv_pow_shift_le R hR (j.val-n.val) (by omega)
        have hnon : 0≤1/R^(j.val-n.val) := by positivity
        simp only [if_pos hj,highCoeff,if_pos hh,norm_mul,Complex.norm_real,Real.norm_of_nonneg hnon]
        have h := mul_le_mul (hc n j) hpow hnon hC
        have h' : ‖c n j‖*(1/R^(j.val-n.val))≤ C/R := by simpa [div_eq_mul_inv] using h
        exact mul_le_mul_of_nonneg_right h' (norm_nonneg _)
      · simp only [if_neg hj,norm_zero]
        positivity
    _ = _ := by rw [coeffL1,Finset.mul_sum]

/-- The aggregate correction costs at most S*C/R times all high mass. -/
theorem jetCorrection_sample_bound {S : ℕ} (k L : ℕ) (R C : ℝ)
    (hR : 1≤ R) (hC : 0≤ C) (c : Fin S→Fin S→ℂ) (hc : ∀ n j,‖c n j‖≤ C)
    (Z : Fin S→ℂ) :
    coeffL1 (sampledCoeff k L (jetCorrection R c Z))≤
      (S:ℝ)*(C/R)*coeffL1 (highCoeff L Z) := by
  change (∑ n : Fin S, ‖sampledCoeff k L (jetCorrection R c Z) n‖)≤
    (S:ℝ)*(C/R)*coeffL1 (highCoeff L Z)
  calc
    _ ≤ ∑ _n : Fin S, (C/R)*coeffL1 (highCoeff L Z) := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : k∣n.val ∧ L≤ n.val
      · simp only [sampledCoeff,if_pos hn]
        exact jetCorrection_point_bound L R C hR hC c hc Z n hn.2
      · simp only [sampledCoeff,if_neg hn,norm_zero]
        exact mul_nonneg (div_nonneg hC (zero_le_one.trans hR)) (coeffL1_nonneg _)
    _ = _ := by simp [coeffL1,mul_assoc]

/-- Reverse triangle inequality in coefficient mass. -/
theorem coeffL1_add_lower {ι : Type*} [Fintype ι] (f h : ι→ℂ) :
    coeffL1 f-coeffL1 h≤ coeffL1 (fun i=> f i+h i) := by
  have he : (fun i=> f i) = (fun i=>(f i+h i)+(-h i)) := by funext i; abel
  have hh : coeffL1 (fun i=>-h i)=coeffL1 h := by simp [coeffL1]
  have hbound := coeffL1_add_le (fun i=> f i+h i) (fun i=>-h i)
  rw [← he,hh] at hbound
  linarith

/-- The same R can work for every jet with the uniform coefficient bound C.
This is the exact mass estimate after (4.2); it retains a positive quarter
of the full-chain mass rather than requiring exact absence of cancellation. -/
theorem jet_samples_quarter {S K : ℕ} (k L : ℕ) (R C A M : ℝ)
    (hR : 1≤ R) (hC : 0≤ C) (hA : 0≤ A) (hM : 0≤ M)
    (c : Fin S→Fin S→ℂ) (hc : ∀ n j,‖c n j‖≤ C) (Z : Fin S→ℂ)
    (hlo : A*M/2≤ coeffL1 (sampledCoeff k L Z))
    (hhi : coeffL1 (highCoeff L Z)≤ A*((K:ℝ)+1/2)*M)
    (hbudget : 4*(S:ℝ)*C*((K:ℝ)+1/2)≤ R) :
    A*M/4≤ coeffL1 (sampledCoeff k L (fun n=> Z n+jetCorrection R c Z n)) := by
  have hRp : 0< R := lt_of_lt_of_le zero_lt_one hR
  have hfactor : (S:ℝ)*(C/R)*((K:ℝ)+1/2)≤1/4 := by
    have he : (S:ℝ)*(C/R)*((K:ℝ)+1/2) =
        ((S:ℝ)*C*((K:ℝ)+1/2))/R := by ring
    rw [he,div_le_iff₀ hRp]
    linarith only [hbudget,show 4*(S:ℝ)*C*((K:ℝ)+1/2)=4*((S:ℝ)*C*((K:ℝ)+1/2)) by ring]
  have hnon : 0≤(S:ℝ)*(C/R) := by positivity
  have hb := jetCorrection_sample_bound k L R C hR hC c hc Z
  have hu := mul_le_mul_of_nonneg_left hhi hnon
  have hsmall : (S:ℝ)*(C/R)*(A*((K:ℝ)+1/2)*M)≤ A*M/4 := by
    calc
      _ = ((S:ℝ)*(C/R)*((K:ℝ)+1/2))*(A*M) := by ring
      _ ≤ (1/4)*(A*M) := mul_le_mul_of_nonneg_right hfactor (mul_nonneg hA hM)
      _ = _ := by ring
  have hm := (hb.trans hu).trans hsmall
  have he : sampledCoeff k L (fun n=> Z n+jetCorrection R c Z n)=
      (fun n=> sampledCoeff k L Z n+sampledCoeff k L (jetCorrection R c Z) n) := by
    funext n
    by_cases hn : k∣n.val ∧ L≤ n.val <;> simp [sampledCoeff,hn]
  rw [he]
  linarith [coeffL1_add_lower (sampledCoeff k L Z) (sampledCoeff k L (jetCorrection R c Z))]

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: SeparatorGraph.lean -/

/-! The concrete separator graph, with two nilpotent end blocks, disjoint
internal chains and arbitrary isolated padding vertices. Its entries are
specified explicitly. The constructed polynomial response satisfies the
coordinate recurrence of this matrix, including all internal input/output.
No compressed reach assumption. Uncompiled proof-body source. -/
noncomputable section
open Polynomial
open scoped Matrix BigOperators
namespace PositiveInvariantSubspace.LJW

structure SeparatorData (d b K : ℕ) where
  A : SquareMatrix d
  B : SquareMatrix b
  hd : 0< d
  hb : 0< b
  nilA : A^d=0
  nilB : B^b=0
  len : Fin K→ℕ
  len_ge : ∀ i,2≤ len i
  H : ℕ
  len_le : ∀ i,len i≤ H
  Q : ℝ
  pad : ℕ

namespace SeparatorData
variable {d b K : ℕ} (P : SeparatorData d b K)

abbrev Vertex := Fin d ⊕ (Internal P.len ⊕ (Fin b ⊕ Fin P.pad))

def oldV (i : Fin d) : P.Vertex := Sum.inl i

def intV (a : Internal P.len) : P.Vertex := Sum.inr (Sum.inl a)

def newV (i : Fin b) : P.Vertex := Sum.inr (Sum.inr (Sum.inl i))

def padV (i : Fin P.pad) : P.Vertex := Sum.inr (Sum.inr (Sum.inr i))

def lastOld : Fin d := ⟨d-1,by have := P.hd; omega⟩

def firstNew : Fin b := ⟨0,P.hb⟩

def lastInternal (i : Fin K) : Internal P.len :=
  ⟨i,⟨P.len i-2,by have := P.len_ge i; omega⟩⟩

def prev (a : Internal P.len) : P.Vertex :=
  if h : a.2.val=0 then P.oldV P.lastOld
  else P.intV ⟨a.1,⟨a.2.val-1,by have := a.2.isLt; omega⟩⟩

def edge (i : Fin K) (j : ℕ) : ℂ := ((P.Q^chainExponent P.H (P.len i) j:ℝ):ℂ)

def oldRow (i : Fin d) : P.Vertex→ℂ
  | Sum.inl j => P.A i j
  | Sum.inr _ => 0

def newRow (i : Fin b) : P.Vertex→ℂ
  | Sum.inr (Sum.inr (Sum.inl j)) => P.B i j
  | _ => 0

def exitRow : P.Vertex→ℂ := fun j=>∑ i : Fin K,
  pointRow (P.intV (P.lastInternal i)) (P.edge i (P.len i-1)) j

/-- No edge enters the old block, leaves the new block for another block,
links different chains internally, or touches padding. Row is destination. -/
def matrix : Matrix P.Vertex P.Vertex ℂ := fun i =>
  match i with
  | Sum.inl j => P.oldRow j
  | Sum.inr (Sum.inl a) => pointRow (P.prev a) (P.edge a.1 a.2.val)
  | Sum.inr (Sum.inr (Sum.inl j)) => fun l=> P.newRow j l+
      if j=P.firstNew then P.exitRow l else 0
  | Sum.inr (Sum.inr (Sum.inr _)) => fun _=>0

theorem action_old (f : P.Vertex→ℂ[X]) (i : Fin d) :
    zAction P.matrix f (P.oldV i)=zAction P.A (fun j=> f (P.oldV j)) i := by
  simp [zAction,polyRow,matrix,oldRow,oldV,Fintype.sum_sum_type]

theorem action_internal (f : P.Vertex→ℂ[X]) (a : Internal P.len) :
    zAction P.matrix f (P.intV a)=chainEdgePolynomial P.Q P.H (P.len a.1) a.2.val*f (P.prev a) := by
  change X*polyRow (pointRow (P.prev a) (P.edge a.1 a.2.val)) f=_
  rw [polyRow_point]
  unfold chainEdgePolynomial edge
  ring

theorem row_new (f : P.Vertex→ℂ[X]) (i : Fin b) :
    polyRow (P.newRow i) f=polyRow (P.B i) (fun j=> f (P.newV j)) := by
  simp [polyRow,newRow,newV,Fintype.sum_sum_type]

theorem row_exit (f : P.Vertex→ℂ[X]) :
    polyRow P.exitRow f=∑ i : Fin K,C (P.edge i (P.len i-1))*f (P.intV (P.lastInternal i)) := by
  unfold exitRow
  rw [polyRow_sum]
  simp only [polyRow_point]

theorem action_new (f : P.Vertex→ℂ[X]) (i : Fin b) :
    zAction P.matrix f (P.newV i)=zAction P.B (fun j=> f (P.newV j)) i+
      if i=P.firstNew then ∑ j : Fin K,
        chainEdgePolynomial P.Q P.H (P.len j) (P.len j-1)*f (P.intV (P.lastInternal j))
      else 0 := by
  classical
  change X*polyRow (fun l=> P.newRow i l+if i=P.firstNew then P.exitRow l else 0) f=_
  rw [polyRow_add,mul_add,P.row_new]
  by_cases h : i=P.firstNew
  · simp only [if_pos h,P.row_exit,zAction,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    unfold chainEdgePolynomial edge
    ring
  · simp [h,polyRow_zero,zAction]

theorem action_pad (f : P.Vertex→ℂ[X]) (i : Fin P.pad) :
    zAction P.matrix f (P.padV i)=0 := by
  simp [zAction,matrix,padV,polyRow_zero]

/-- The two block responses and the response to a unit input at the entry of B. -/
def oldResponse (v : P.Vertex→ℂ) : Fin d→ℂ[X] := powerResponse P.A d (fun i=> v (P.oldV i))

def newResponse (v : P.Vertex→ℂ) : Fin b→ℂ[X] := powerResponse P.B b (fun i=> v (P.newV i))

def entryResponse : Fin b→ℂ[X] := powerResponse P.B b (fun i=> if i=P.firstNew then 1 else 0)

def chain (v : P.Vertex→ℂ) (i : Fin K) (n : ℕ) : ℂ[X] :=
  chainState (paddedChainInput (P.len i) (fun j=> C (v (P.intV ⟨i,j⟩))))
    (chainEdgePolynomial P.Q P.H (P.len i)) (P.oldResponse v P.lastOld) n

def exit (v : P.Vertex→ℂ) : ℂ[X] := ∑ i : Fin K,P.chain v i (P.len i)

def response (v : P.Vertex→ℂ) : P.Vertex→ℂ[X]
  | Sum.inl i => P.oldResponse v i
  | Sum.inr (Sum.inl a) => P.chain v a.1 (internalPos a)
  | Sum.inr (Sum.inr (Sum.inl i)) => P.newResponse v i+P.exit v*P.entryResponse i
  | Sum.inr (Sum.inr (Sum.inr i)) => C (v (P.padV i))

theorem internal_equation (v : P.Vertex→ℂ) (a : Internal P.len) :
    P.response v (P.intV a)=C (v (P.intV a))+
      chainEdgePolynomial P.Q P.H (P.len a.1) a.2.val*P.response v (P.prev a) := by
  rcases a with ⟨i,⟨j,hj⟩⟩
  cases j with
  | zero =>
    simp [response,intV,prev,internalPos,chain,paddedChainInput,chainState,hj,oldV]
  | succ j =>
    have hj' : j< P.len i-1 := by omega
    simp [response,intV,prev,internalPos,chain,paddedChainInput,chainState,hj,hj',Nat.succ_ne_zero]

theorem exit_one (v : P.Vertex→ℂ) (i : Fin K) :
    P.chain v i (P.len i)=chainEdgePolynomial P.Q P.H (P.len i) (P.len i-1)*
      P.response v (P.intV (P.lastInternal i)) := by
  have hl := P.len_ge i
  have hpos : internalPos (P.lastInternal i)=P.len i-1 := by
    simp only [internalPos,lastInternal]; omega
  change P.chain v i (P.len i)=_ * P.chain v i (internalPos (P.lastInternal i))
  rw [hpos]
  -- Use the recurrence at the terminal edge, whose new input is zero.
  let u := paddedChainInput (P.len i) (fun j=> C (v (P.intV ⟨i,j⟩)))
  let w := chainEdgePolynomial P.Q P.H (P.len i)
  let a := P.oldResponse v P.lastOld
  have he : chainState u w a (P.len i-1+1)=u (P.len i-1)+w (P.len i-1)*chainState u w a (P.len i-1) := rfl
  have hu : u (P.len i-1)=0 := by simp [u,paddedChainInput]
  rw [hu,zero_add,show P.len i-1+1=P.len i by omega] at he
  exact he

/-- The explicit candidate solves the full matrix recurrence. This is a
constructive proof of the graph-to-response bridge; all inputs are arbitrary. -/
theorem response_equation (v : P.Vertex→ℂ) (i : P.Vertex) :
    P.response v i=C (v i)+zAction P.matrix (P.response v) i := by
  rcases i with i|i
  · change P.oldResponse v i=C (v (P.oldV i))+zAction P.matrix (P.response v) (P.oldV i)
    rw [P.action_old]
    exact powerResponse_equation P.A d P.nilA (fun j=> v (P.oldV j)) i
  · rcases i with a|i
    · change P.response v (P.intV a)=C (v (P.intV a))+zAction P.matrix (P.response v) (P.intV a)
      rw [P.action_internal]
      exact P.internal_equation v a
    · rcases i with j|j
      · change P.newResponse v j+P.exit v*P.entryResponse j =
          C (v (P.newV j))+zAction P.matrix (P.response v) (P.newV j)
        rw [P.action_new]
        change P.newResponse v j+P.exit v*P.entryResponse j =
          C (v (P.newV j))+(zAction P.B (fun i=> P.newResponse v i+P.exit v*P.entryResponse i) j+
            if j=P.firstNew then ∑ i : Fin K,chainEdgePolynomial P.Q P.H (P.len i) (P.len i-1)*
              P.response v (P.intV (P.lastInternal i)) else 0)
        rw [zAction_add_input,zAction_mul_input]
        have he : (∑ i : Fin K,chainEdgePolynomial P.Q P.H (P.len i) (P.len i-1)*
            P.response v (P.intV (P.lastInternal i)))=P.exit v := by
          unfold exit
          apply Finset.sum_congr rfl
          intro i _
          exact (P.exit_one v i).symm
        rw [he]
        have hnew := powerResponse_equation P.B b P.nilB (fun i=> v (P.newV i)) j
        have hent := powerResponse_equation P.B b P.nilB (fun i=> if i=P.firstNew then 1 else 0) j
        change P.newResponse v j = C (v (P.newV j))+zAction P.B (P.newResponse v) j at hnew
        change P.entryResponse j=C (if j=P.firstNew then 1 else 0)+zAction P.B P.entryResponse j at hent
        -- Use the two equations only on the left hand side.
        calc
          _ = (C (v (P.newV j))+zAction P.B (P.newResponse v) j)+
              P.exit v*(C (if j=P.firstNew then 1 else 0)+zAction P.B P.entryResponse j) := by
            rw [← hnew,← hent]
          _ = _ := by by_cases h : j=P.firstNew <;> simp [h] <;> ring
      · change C (v (P.padV j))=C (v (P.padV j))+zAction P.matrix (P.response v) (P.padV j)
        rw [P.action_pad,add_zero]


/-- Actual powers, for every n, of the full separator matrix. -/
theorem response_coeff (v : P.Vertex→ℂ) (i : P.Vertex) (n : ℕ) :
    (P.response v i).coeff n=(P.matrix^n *ᵥ v) i :=
  response_coeff_of_equation P.matrix v (P.response v) (P.response_equation v) n i

def transfer (v y : P.Vertex→ℂ) : ℂ[X] := polyRow y (P.response v)

theorem transfer_coeff (v y : P.Vertex→ℂ) (n : ℕ) :
    (P.transfer v y).coeff n=∑ i,y i*(P.matrix^n *ᵥ v) i :=
  scalarResponse_coeff P.matrix v y (P.response v) (P.response_equation v) n

end SeparatorData
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: SeparatorTransfer.lean -/

/-! Exact transfer decomposition of the concrete separator matrix. The
complete response includes both old blocks, all proper prefixes, suffixes,
internal segments (including identity paths), and isolated padding. Connect
its actual coefficients to the arrays in PathMass and ReachBudget.
Uncompiled proof-body source. -/
noncomputable section
open Polynomial
open scoped Matrix BigOperators
namespace PositiveInvariantSubspace.LJW

/-- Reconstruction of the full product from its bounded convolution array. -/
theorem arrayPolynomial_convolution {d b : ℕ} (f : Fin d→ℂ) (g : Fin b→ℂ) :
    arrayPolynomial (arrayConvolution f g)=arrayPolynomial f*arrayPolynomial g := by
  ext n
  rw [arrayPolynomial_coeff]
  by_cases hn : n< d+b
  · simp [hn,arrayConvolution]
  · simp [hn,arrayConvolution_outside f g n (by omega)]

/-- Coefficients of a shifted array, with zero padding on both ends. -/
theorem coeff_X_pow_array {d S : ℕ} (f : Fin d→ℂ) (l : ℕ) (n : Fin S) :
    (X^l*arrayPolynomial f).coeff n.val=shiftArray l f n := by
  classical
  unfold arrayPolynomial shiftArray
  rw [Finset.mul_sum,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [show (X:ℂ[X])^l*(C (f i)*X^i.val)=C (f i)*X^(l+i.val) by rw [pow_add]; ring]
  simp [Polynomial.coeff_C_mul_X_pow,eq_comm]

theorem sum_single_source {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (u i : ι) :
    (A *ᵥ (fun j=> if j=u then 1 else 0)) i=A i u := by
  classical
  rw [Matrix.mulVec_apply_eq_sum,Finset.sum_eq_single u]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

namespace SeparatorData
variable {d b K : ℕ} (P : SeparatorData d b K)

def leftCoeffs (v : P.Vertex→ℂ) : Fin d→ℂ := lastObservation P.A P.hd (fun j=> v (P.oldV j))

def rightCoeffs (y : P.Vertex→ℂ) : Fin b→ℂ := firstObservation P.B P.hb (fun j=> y (P.newV j))

theorem oldResponse_last (v : P.Vertex→ℂ) :
    P.oldResponse v P.lastOld=arrayPolynomial (P.leftCoeffs v) := by
  rfl

theorem entryResponse_observe (y : P.Vertex→ℂ) :
    polyRow (fun i=> y (P.newV i)) P.entryResponse=arrayPolynomial (P.rightCoeffs y) := by
  ext n
  rw [polyRow_coeff,arrayPolynomial_coeff]
  unfold entryResponse
  simp only [powerResponse_coeff P.B b P.nilB,sum_single_source]
  by_cases hn : n< b
  · simp [hn,rightCoeffs,firstObservation,firstNew]
  · have hp := pow_zero_of_le P.B b n P.nilB (by omega)
    simp [hn,hp]

def oldPoly (v y : P.Vertex→ℂ) : ℂ[X] :=
  polyRow (fun i=> y (P.oldV i)) (P.oldResponse v)+
  polyRow (fun i=> y (P.newV i)) (P.newResponse v)+
  ∑ i : Fin P.pad,C (y (P.padV i)*v (P.padV i))

def prefixPoly (v y : P.Vertex→ℂ) (a : Internal P.len) : ℂ[X] :=
  C (y (P.intV a))*segmentPolynomial P.Q P.H (P.len a.1) 0 (internalPos a)*
    arrayPolynomial (P.leftCoeffs v)

def suffixPoly (v y : P.Vertex→ℂ) (a : Internal P.len) : ℂ[X] :=
  C (v (P.intV a))*segmentPolynomial P.Q P.H (P.len a.1) (internalPos a) (P.len a.1)*
    arrayPolynomial (P.rightCoeffs y)

def insidePoly (v y : P.Vertex→ℂ) (a c : Internal P.len) : ℂ[X] :=
  if a.1=c.1 ∧ internalPos a≤ internalPos c then
    C (v (P.intV a)*y (P.intV c))*segmentPolynomial P.Q P.H (P.len a.1) (internalPos a) (internalPos c)
  else 0

def fullPoly (v y : P.Vertex→ℂ) : ℂ[X] := ∑ i : Fin K,
  C ((P.Q^P.H:ℝ):ℂ)*X^(P.len i)*
    (arrayPolynomial (P.leftCoeffs v)*arrayPolynomial (P.rightCoeffs y))

/-- Converting a sum over the current chain to the complete internal vertex
set. The indicator uses a chain equality, not only the position. -/
theorem chain_inside_sum (v : P.Vertex→ℂ) (c : Internal P.len) :
    (∑ j : Fin (P.len c.1-1), if j.val+1≤ internalPos c then
      segmentPolynomial P.Q P.H (P.len c.1) (j.val+1) (internalPos c)*C (v (P.intV ⟨c.1,j⟩)) else 0)=
    ∑ a : Internal P.len, if a.1=c.1 ∧ internalPos a≤ internalPos c then
      segmentPolynomial P.Q P.H (P.len a.1) (internalPos a) (internalPos c)*C (v (P.intV a)) else 0 := by
  classical
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single c.1]
  · apply Finset.sum_congr rfl
    intro j _
    simp [internalPos]
  · intro i _ hi
    simp [hi]
  · simp

theorem internal_observation (v y : P.Vertex→ℂ) (c : Internal P.len) :
    C (y (P.intV c))*P.chain v c.1 (internalPos c)=
    P.prefixPoly v y c+∑ a : Internal P.len,P.insidePoly v y a c := by
  have h := chainPolynomial_response P.Q P.H (P.len c.1) (internalPos c)
    (by have := P.len_ge c.1; omega) (internalPos_lt c).le
    (fun j=> v (P.intV ⟨c.1,j⟩)) (P.oldResponse v P.lastOld)
  change P.chain v c.1 (internalPos c)=_ at h
  rw [h,P.oldResponse_last,P.chain_inside_sum,mul_add,Finset.mul_sum]
  unfold prefixPoly
  refine congrArg₂ (· + ·) (mul_assoc _ _ _).symm ?_
  apply Finset.sum_congr rfl
  intro a _
  unfold insidePoly
  by_cases ha : a.1=c.1 ∧ internalPos a≤ internalPos c
  · simp only [if_pos ha,map_mul]
    ring
  · simp [ha]

theorem exit_expanded (v : P.Vertex→ℂ) :
    P.exit v = (∑ i : Fin K,C ((P.Q^P.H:ℝ):ℂ)*X^(P.len i)*arrayPolynomial (P.leftCoeffs v))+
      ∑ a : Internal P.len,
        segmentPolynomial P.Q P.H (P.len a.1) (internalPos a) (P.len a.1)*C (v (P.intV a)) := by
  classical
  unfold exit
  have h (i : Fin K) := chainPolynomial_exit P.Q P.H (P.len i)
    (by have := P.len_ge i; omega) (P.len_le i)
    (fun j=> v (P.intV ⟨i,j⟩)) (P.oldResponse v P.lastOld)
  have he (i : Fin K) : P.chain v i (P.len i)=
      C ((P.Q^P.H:ℝ):ℂ)*X^(P.len i)*arrayPolynomial (P.leftCoeffs v)+
        ∑ j : Fin (P.len i-1),segmentPolynomial P.Q P.H (P.len i) (j.val+1) (P.len i)*
          C (v (P.intV ⟨i,j⟩)) := by
    simpa only [chain,P.oldResponse_last, mul_assoc] using h i
  simp only [he,Finset.sum_add_distrib,Fintype.sum_sigma,internalPos]

theorem exit_observation (v y : P.Vertex→ℂ) :
    P.exit v*arrayPolynomial (P.rightCoeffs y)=P.fullPoly v y+
      ∑ a : Internal P.len,P.suffixPoly v y a := by
  rw [P.exit_expanded,add_mul,Finset.sum_mul,Finset.sum_mul]
  unfold fullPoly suffixPoly
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro a _
    ring

/-- Full transfer expressed as old blocks, internal observation, and the
terminal input propagated through B. All four sets of input coordinates
and all four sets of output coordinates are included. -/
theorem transfer_blocks (v y : P.Vertex→ℂ) :
    P.transfer v y = P.oldPoly v y+
      (∑ c : Internal P.len,C (y (P.intV c))*P.chain v c.1 (internalPos c))+
      P.exit v*arrayPolynomial (P.rightCoeffs y) := by
  classical
  have hnew : (∑ j : Fin b,C (y (P.newV j))*(P.newResponse v j+P.exit v*P.entryResponse j))=
      polyRow (fun j=> y (P.newV j)) (P.newResponse v)+P.exit v*arrayPolynomial (P.rightCoeffs y) := by
    change polyRow (fun j=> y (P.newV j)) (fun j=> P.newResponse v j+P.exit v*P.entryResponse j)=_
    rw [polyRow_add_input,polyRow_mul_input,P.entryResponse_observe]
  unfold transfer oldPoly
  simp only [polyRow,Fintype.sum_sum_type,response]
  -- Keep the block observations factored, and use the previously proved
  -- new-block identity rather than expanding any matrix powers here.
  change (∑ i : Fin d,C (y (P.oldV i))*P.oldResponse v i)+
      ((∑ a : Internal P.len,C (y (P.intV a))*P.chain v a.1 (internalPos a))+
       ((∑ j : Fin b,C (y (P.newV j))*(P.newResponse v j+P.exit v*P.entryResponse j))+
        ∑ i : Fin P.pad,C (y (P.padV i))*C (v (P.padV i)))) = _
  rw [hnew]
  simp only [polyRow,map_mul]
  abel

/-- Exact polynomial identity for the actual full matrix. The final sum
includes all length-zero internal contributions. -/
theorem transfer_decomposition (v y : P.Vertex→ℂ) :
    P.transfer v y=P.oldPoly v y+P.fullPoly v y+
      ((∑ a : Internal P.len,P.prefixPoly v y a)+
       (∑ a : Internal P.len,P.suffixPoly v y a)+
       (∑ a : Internal P.len,∑ c : Internal P.len,P.insidePoly v y a c)) := by
  rw [P.transfer_blocks,P.exit_observation]
  simp only [P.internal_observation,Finset.sum_add_distrib]
  have hswap : (∑ c : Internal P.len,∑ a : Internal P.len,P.insidePoly v y a c)=
      ∑ a : Internal P.len,∑ c : Internal P.len,P.insidePoly v y a c := Finset.sum_comm
  rw [hswap]
  abel

/-- Once the sampling window is above both old block dimensions, its old
term really vanishes. No constraint is imposed on the old input or output. -/
theorem oldPoly_coeff_zero (v y : P.Vertex→ℂ) (n : ℕ) (hdn : d≤ n) (hbn : b≤ n) :
    (P.oldPoly v y).coeff n=0 := by
  have hn : n≠0 := by have := P.hd; omega
  unfold oldPoly oldResponse newResponse
  simp only [Polynomial.coeff_add,polyRow_coeff,powerResponse_coeff P.A d P.nilA,
    powerResponse_coeff P.B b P.nilB,pow_zero_of_le P.A d n P.nilA hdn,
    pow_zero_of_le P.B b n P.nilB hbn,Matrix.zero_mulVec,Pi.zero_apply,mul_zero,
    Finset.sum_const_zero,Polynomial.finsetSum_coeff,Polynomial.coeff_C,hn,if_false,add_zero]

theorem prefixPoly_coeff (v y : P.Vertex→ℂ) (a : Internal P.len) {S : ℕ} (n : Fin S) :
    (P.prefixPoly v y a).coeff n.val=prefixTerms P.len P.Q P.H (P.leftCoeffs v)
      (fun i=> y (P.intV i)) a n := by
  rw [prefixPoly,mul_assoc,Polynomial.coeff_C_mul,coeff_segment_array]
  unfold prefixTerms
  rw [Nat.sub_zero, mul_assoc]

theorem suffixPoly_coeff (v y : P.Vertex→ℂ) (a : Internal P.len) {S : ℕ} (n : Fin S) :
    (P.suffixPoly v y a).coeff n.val=suffixTerms P.len P.Q P.H (P.rightCoeffs y)
      (fun i=> v (P.intV i)) a n := by
  rw [suffixPoly,mul_assoc,Polynomial.coeff_C_mul,coeff_segment_array]
  unfold suffixTerms
  ring

theorem insidePoly_coeff (v y : P.Vertex→ℂ) (a c : Internal P.len) {S : ℕ} (n : Fin S) :
    (P.insidePoly v y a c).coeff n.val=insideTerms P.len P.Q P.H
      (fun i=> v (P.intV i)) (fun i=> y (P.intV i)) a c n := by
  unfold insidePoly insideTerms
  by_cases h : a.1=c.1 ∧ internalPos a≤ internalPos c
  · rw [if_pos h, segmentPolynomial, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    simp only [h.1, h.2, true_and, eq_comm]
  · have h' : ¬(a.1=c.1 ∧ internalPos a≤ internalPos c ∧ n.val=internalPos c-internalPos a) :=
      fun z=> h ⟨z.1,z.2.1⟩
    simp [h,h']

theorem fullPoly_coeff (v y : P.Vertex→ℂ) {S : ℕ} (n : Fin S) :
    (P.fullPoly v y).coeff n.val=((P.Q^P.H:ℝ):ℂ)*windowCoeff P.len
      (arrayConvolution (P.leftCoeffs v) (P.rightCoeffs y)) n.val := by
  unfold fullPoly windowCoeff
  rw [←arrayPolynomial_convolution,Polynomial.finsetSum_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc,Polynomial.coeff_C_mul,coeff_X_pow_array]
  rfl

/-- The former hZ premise of the high-window estimates is now the conclusion
of the explicit graph computation, valid at every coefficient index. -/
theorem power_transfer_decomposition (v y : P.Vertex→ℂ) {S : ℕ} (n : Fin S) :
    (∑ i,y i*(P.matrix^n.val *ᵥ v) i)=(P.oldPoly v y).coeff n.val+
      ((P.Q^P.H:ℝ):ℂ)*windowCoeff P.len
        (arrayConvolution (P.leftCoeffs v) (P.rightCoeffs y)) n.val+
      properError P.len P.Q P.H (P.leftCoeffs v) (P.rightCoeffs y)
        (fun i=> v (P.intV i)) (fun i=> y (P.intV i)) n := by
  rw [←P.transfer_coeff,P.transfer_decomposition]
  simp only [Polynomial.coeff_add,P.fullPoly_coeff,Polynomial.finsetSum_coeff,P.prefixPoly_coeff,
    P.suffixPoly_coeff,P.insidePoly_coeff,properError]

end SeparatorData
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: SeparatorReach.lean -/

/-! The window inequalities instantiated on the actual separator matrix.
The observations and the proper-path budget are connected to the powers of
that matrix. This does not yet establish the simultaneous finite Split or
its infinite-tower instance. Uncompiled proof-body source. -/
noncomputable section
open scoped Matrix BigOperators
namespace PositiveInvariantSubspace.LJW

namespace SeparatorData
variable {d b K : ℕ} (P : SeparatorData d b K)

def powerCoeffs (v y : P.Vertex→ℂ) (S : ℕ) : Fin S→ℂ :=
  fun n=>∑ i,y i*(P.matrix^n.val *ᵥ v) i

/-- The actual endpoint observations have the compatible complementary
residues. This is derived from the degree-one end blocks. -/
theorem convolution_sector (N k r : ℕ)
    (hA : GradedWidth P.A N 1) (hB : GradedWidth P.B N 1)
    (hLast : Nat.ModEq N P.lastOld.val 0)
    (v y : P.Vertex→ℂ)
    (hv : ∀ i : Fin d,v (P.oldV i)≠0 → Nat.ModEq (Nat.gcd N k) i.val r)
    (hy : ∀ i : Fin b,y (P.newV i)≠0 → Nat.ModEq (Nat.gcd N k) i.val r)
    (a : Fin (d+b)) (ha : arrayConvolution (P.leftCoeffs v) (P.rightCoeffs y) a≠0) :
    Nat.gcd N k∣a.val := by
  have hg := Nat.gcd_dvd_left N k
  apply arrayConvolution_graded (g:=Nat.gcd N k) (r:=r) (P.leftCoeffs v) (P.rightCoeffs y) _ _ a ha
  · intro i hi
    exact graded_last_observation P.A hA hg P.lastOld (hLast.of_dvd hg) r i.val
      (fun j=> v (P.oldV j)) hv hi
  · intro i hi
    exact graded_first_observation P.B hB hg P.firstNew (by rfl) r i.val
      (fun j=> y (P.newV j)) hy hi

/-- Instantiation of both high-window estimates, with all full-matrix
power observations, not a selected block or a rank argument. -/
theorem actual_window_bounds (N C k Lmin S : ℕ)
    (hN : 0< N) (hK : 0< K) (hk : 0< k) (hkK : k∣K) (hD : d+b≤ K*C)
    (hlen : P.len=fun i=> gradedLength N K C i.val)
    (hlo : ∀ i : Fin K,Lmin≤ P.len i)
    (hhi : ∀ i : Fin K,∀ a : Fin (d+b),P.len i+a.val< S)
    (hdL : d≤ Lmin) (hbL : b≤ Lmin)
    (c cf ch V W : ℝ) (hc : 0< c) (hcf : 0< cf) (hch : 0< ch)
    (hV : 0≤ V) (hW : 0≤ W)
    (hQ : P.Q=reachQ c cf ch (Fintype.card (Internal P.len):ℝ) V W)
    (v y : P.Vertex→ℂ)
    (hF : ∀ a, arrayConvolution (P.leftCoeffs v) (P.rightCoeffs y) a≠0 → Nat.gcd N k∣a.val)
    (hf : cf≤ coeffL1 (P.leftCoeffs v)) (hg : ch≤ coeffL1 (P.rightCoeffs y))
    (hconv : c*coeffL1 (P.leftCoeffs v)*coeffL1 (P.rightCoeffs y)≤
      coeffL1 (arrayConvolution (P.leftCoeffs v) (P.rightCoeffs y)))
    (hv : ∀ a : Internal P.len,‖v (P.intV a)‖≤ V)
    (hy : ∀ a : Internal P.len,‖y (P.intV a)‖≤ W) :
    P.Q^P.H*coeffL1 (arrayConvolution (P.leftCoeffs v) (P.rightCoeffs y))/2≤
      coeffL1 (sampledCoeff k Lmin (P.powerCoeffs v y S)) ∧
    coeffL1 (highCoeff Lmin (P.powerCoeffs v y S))≤
      P.Q^P.H*((K:ℝ)+1/2)*coeffL1 (arrayConvolution (P.leftCoeffs v) (P.rightCoeffs y)) := by
  let F := arrayConvolution (P.leftCoeffs v) (P.rightCoeffs y)
  let E : Fin S→ℂ := properError P.len P.Q P.H (P.leftCoeffs v) (P.rightCoeffs y)
    (fun i=> v (P.intV i)) (fun i=> y (P.intV i))
  let O : Fin S→ℂ := fun n=>(P.oldPoly v y).coeff n.val
  have hQ1 : 1≤ P.Q := by rw [hQ]; exact reachQ_ge_one c cf ch _ V W
  have hE : coeffL1 E≤ P.Q^P.H*coeffL1 F/2 := by
    dsimp [E,F]
    rw [hQ]
    exact properError_half P.len P.H P.len_le c cf ch V W hc hcf hch hV hW
      (P.leftCoeffs v) (P.rightCoeffs y) (fun i=> v (P.intV i)) (fun i=> y (P.intV i))
      hf hg hconv hv hy
  have hZ (n : Fin S) : P.powerCoeffs v y S n=O n+((P.Q^P.H:ℝ):ℂ)*
      windowCoeff (fun i : Fin K=> gradedLength N K C i.val) F n.val+E n := by
    rw [←hlen]
    exact P.power_transfer_decomposition v y n
  have hO : ∀ n : Fin S,Lmin≤ n.val → O n=0 := fun n hn=>
    P.oldPoly_coeff_zero v y n.val (hdL.trans hn) (hbL.trans hn)
  exact gradedWindow_two_bounds N K C (d+b) S k Lmin hN hK hk hkK hD
    (by simpa only [hlen] using hlo) (by simpa only [hlen] using hhi)
    F hF (P.powerCoeffs v y S) O E (P.Q^P.H) (by positivity) hO hZ hE

end SeparatorData

/-- Extract a retained observation from the mass inequality itself. The
positivity of the margin excludes all masked-out coordinates. -/
theorem retained_large {S : ℕ} (hS : 0< S) (k Lmin : ℕ) (Z : Fin S→ℂ)
    (m : ℝ) (hm : 0< m) (h : m≤ coeffL1 (sampledCoeff k Lmin Z)) :
    ∃ n : Fin S,k∣n.val ∧ Lmin≤ n.val ∧ m/(S:ℝ)≤‖Z n‖ := by
  classical
  have hSr : 0<(S:ℝ) := by exact_mod_cast hS
  have hmr : 0< m/(S:ℝ) := div_pos hm hSr
  by_contra! hn
  have hterm : ∀ i : Fin S,‖sampledCoeff k Lmin Z i‖< m/(S:ℝ) := by
    intro i
    by_cases hi : k∣i.val ∧ Lmin≤ i.val
    · simpa [sampledCoeff,hi] using hn i hi.1 hi.2
    · simpa [sampledCoeff,hi] using hmr
  have hne : (Finset.univ : Finset (Fin S)).Nonempty := ⟨⟨0,hS⟩,Finset.mem_univ _⟩
  have hsum := Finset.sum_lt_sum_of_nonempty hne (fun i _=> hterm i)
  change (∑ i : Fin S,‖sampledCoeff k Lmin Z i‖)<∑ _i : Fin S,m/(S:ℝ) at hsum
  simp only [Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul] at hsum
  rw [show (S:ℝ)*(m/(S:ℝ))=m by field_simp] at hsum
  exact (not_lt_of_ge h) hsum

section Scaling
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scalar rescaling is exact on matrix powers. -/
theorem matrix_smul_power (A : Matrix ι ι ℂ) (c : ℂ) (n : ℕ) :
    (c • A)^n=c^n • A^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _=(c^n • A^n)*(c • A) := by rw [pow_succ,ih]
      _=(c^n*c) • (A^n*A) := by rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      _=_ := by rw [←pow_succ,←pow_succ]

theorem scalar_power_observe (A : Matrix ι ι ℂ) (v y : ι→ℂ) (c : ℂ) (n : ℕ) :
    (∑ i,y i*((c • A)^n *ᵥ v) i)=c^n*(∑ i,y i*(A^n *ᵥ v) i) := by
  rw [matrix_smul_power,Matrix.smul_mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

/-- The real loss in passing from the scaled graph to the physical graph is
at most R^(S-1). No lower bound on individual physical edges is assumed. -/
theorem physical_observation (A : Matrix ι ι ℂ) (v y : ι→ℂ)
    (R : ℝ) (hR : 1≤ R) (S : ℕ) (n : Fin S) (m : ℝ) (hm : 0≤ m)
    (h : m≤‖∑ i,y i*(A^n.val *ᵥ v) i‖) :
    m/R^(S-1)≤‖∑ i,y i*((((R⁻¹:ℝ):ℂ) • A)^n.val *ᵥ v) i‖ := by
  have hRp : 0< R := lt_of_lt_of_le zero_lt_one hR
  -- The last expression is a scalar observation of the *entire* physical matrix.
  change m/R^(S-1)≤‖∑ i,y i*((((R⁻¹:ℝ):ℂ) • A)^n.val *ᵥ v) i‖
  rw [scalar_power_observe,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_pow]
  have hp : R^n.val≤ R^(S-1) := pow_le_pow_right₀ hR (by have := n.isLt; omega)
  have hr : 0< R^n.val := by positivity
  calc
    _≤ m/R^n.val := div_le_div_of_nonneg_left hm hr hp
    _≤(R^n.val)⁻¹*‖∑ i,y i*(A^n.val *ᵥ v) i‖ := by
      rw [div_eq_mul_inv,mul_comm m]
      exact mul_le_mul_of_nonneg_left h (by positivity)

end Scaling
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: PaddedMatrix.lean -/

/-! Exact matrix reindexing and zero padding on the complement of an explicit
embedding. Positive powers commute with the padding, while degree zero is
intentionally treated separately (the padded identity is not the identity).
This supplies the connection between the disjoint separator vertex type and
an actual finite coordinate space. Uncompiled proof-body source. -/
noncomputable section
open scoped Matrix BigOperators
namespace PositiveInvariantSubspace.LJW

section Reindex
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def transported (e : ι≃κ) (A : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  fun i j=> A (e.symm i) (e.symm j)

@[simp] theorem transported_apply (e : ι≃κ) (A : Matrix ι ι ℂ) (i j : ι) :
    transported e A (e i) (e j)=A i j := by simp [transported]

theorem transported_one (e : ι≃κ) : transported e (1 : Matrix ι ι ℂ)=1 := by
  ext i j
  by_cases h : i=j
  · subst j; simp [transported,Matrix.one_apply]
  · have hn : e.symm i≠e.symm j := fun he=> h (e.symm.injective he)
    simp [transported,Matrix.one_apply,h,hn]

theorem transported_mul (e : ι≃κ) (A B : Matrix ι ι ℂ) :
    transported e (A*B)=transported e A*transported e B := by
  ext i j
  change (A*B) (e.symm i) (e.symm j)=(transported e A*transported e B) i j
  rw [Matrix.mul_apply,Matrix.mul_apply,←e.sum_comp (fun l=> transported e A i l*transported e B l j)]
  simp [transported]

theorem transported_pow (e : ι≃κ) (A : Matrix ι ι ℂ) (n : ℕ) :
    transported e (A^n)=(transported e A)^n := by
  induction n with
  | zero => simpa using transported_one e
  | succ n ih => rw [pow_succ,transported_mul,ih,pow_succ]

theorem transported_mulVec (e : ι≃κ) (A : Matrix ι ι ℂ) (v : κ→ℂ) (i : ι) :
    (transported e A *ᵥ v) (e i)=(A *ᵥ (fun j=> v (e j))) i := by
  rw [Matrix.mulVec_apply_eq_sum,←e.sum_comp (fun j=> transported e A (e i) j*v j),Matrix.mulVec_apply_eq_sum]
  simp [transported]

theorem transported_observe (e : ι≃κ) (A : Matrix ι ι ℂ) (v y : κ→ℂ) (n : ℕ) :
    (∑ i,y i*((transported e A)^n *ᵥ v) i)=
      ∑ i,y (e i)*(A^n *ᵥ (fun j=> v (e j))) i := by
  rw [←transported_pow,←e.sum_comp (fun i=> y i*(transported e (A^n) *ᵥ v) i)]
  simp only [transported_mulVec]

end Reindex

section Complement
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

abbrev Outside (e : ι↪κ) := {i : κ // i∉Set.range e}

/-- The missing coordinates are the actual complement, not an unspecified
bijection or additional mathematical premise. -/
def completeEmbedding (e : ι↪κ) : (ι⊕Outside e)≃κ := by
  classical
  apply Equiv.ofBijective (fun i=> i.elim e Subtype.val)
  constructor
  · intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (e.injective h)
    · exact False.elim (y.property ⟨x,h⟩)
    · exact False.elim (x.property ⟨y,h.symm⟩)
    · exact congrArg Sum.inr (Subtype.ext h)
  · intro x
    by_cases h : x∈Set.range e
    · obtain ⟨i,hi⟩ := h
      exact ⟨Sum.inl i,hi⟩
    · exact ⟨Sum.inr ⟨x,h⟩,rfl⟩

@[simp] theorem completeEmbedding_inl (e : ι↪κ) (i : ι) :
    completeEmbedding e (Sum.inl i)=e i := rfl

@[simp] theorem completeEmbedding_inr (e : ι↪κ) (i : Outside e) :
    completeEmbedding e (Sum.inr i)=i.val := rfl

def zeroBlock {τ : Type*} (A : Matrix ι ι ℂ) : Matrix (ι⊕τ) (ι⊕τ) ℂ
  | Sum.inl i,Sum.inl j=> A i j
  | _,_=>0

theorem zeroBlock_mul {τ : Type*} [Fintype τ] (A B : Matrix ι ι ℂ) :
    zeroBlock (τ:=τ) (A*B)=zeroBlock A*zeroBlock B := by
  classical
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [zeroBlock,Matrix.mul_apply,Fintype.sum_sum_type]

theorem zeroBlock_pow_succ {τ : Type*} [Fintype τ] [DecidableEq τ]
    (A : Matrix ι ι ℂ) (n : ℕ) : (zeroBlock (τ:=τ) A)^(n+1)=zeroBlock (A^(n+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,←zeroBlock_mul,←pow_succ]

theorem zeroBlock_observe {τ : Type*} [Fintype τ] (A : Matrix ι ι ℂ)
    (v y : ι⊕τ→ℂ) :
    (∑ i,y i*(zeroBlock A *ᵥ v) i)=∑ i : ι,y (Sum.inl i)*(A *ᵥ (fun j=> v (Sum.inl j))) i := by
  simp [zeroBlock,Matrix.mulVec_apply_eq_sum,Fintype.sum_sum_type]

/-- Extend by zero to the actual finite coordinate space, preserving the
specified old and internal indices. -/
def paddedMatrix (e : ι↪κ) (A : Matrix ι ι ℂ) : Matrix κ κ ℂ := by
  classical
  exact transported (completeEmbedding e) (zeroBlock (τ:=Outside e) A)

@[simp] theorem paddedMatrix_apply (e : ι↪κ) (A : Matrix ι ι ℂ) (i j : ι) :
    paddedMatrix e A (e i) (e j)=A i j := by
  classical
  change transported (completeEmbedding e) (zeroBlock A) ((completeEmbedding e) (Sum.inl i))
    ((completeEmbedding e) (Sum.inl j))=A i j
  rw [transported_apply]
  rfl

theorem paddedMatrix_support (e : ι↪κ) (A : Matrix ι ι ℂ) (i j : κ)
    (h : paddedMatrix e A i j≠0) : ∃ a b : ι,i=e a ∧ j=e b ∧ A a b≠0 := by
  classical
  obtain ⟨a,rfl⟩ := (completeEmbedding e).surjective i
  obtain ⟨b,rfl⟩ := (completeEmbedding e).surjective j
  rcases a with a|a <;> rcases b with b|b
  · refine ⟨a,b,rfl,rfl,?_⟩
    simpa only [paddedMatrix,transported_apply,zeroBlock] using h
  · exact False.elim (h (by simp only [paddedMatrix,transported_apply,zeroBlock]))
  · exact False.elim (h (by simp only [paddedMatrix,transported_apply,zeroBlock]))
  · exact False.elim (h (by simp only [paddedMatrix,transported_apply,zeroBlock]))

theorem paddedMatrix_pow_succ (e : ι↪κ) (A : Matrix ι ι ℂ) (n : ℕ) :
    (paddedMatrix e A)^(n+1)=paddedMatrix e (A^(n+1)) := by
  classical
  unfold paddedMatrix
  rw [←transported_pow,zeroBlock_pow_succ]

theorem paddedMatrix_observe (e : ι↪κ) (A : Matrix ι ι ℂ) (v y : κ→ℂ) (n : ℕ)
    (hn : 0< n) :
    (∑ i,y i*((paddedMatrix e A)^n *ᵥ v) i)=
      ∑ i,y (e i)*(A^n *ᵥ (fun j=> v (e j))) i := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [paddedMatrix_pow_succ]
  unfold paddedMatrix
  -- Reindex the entire padded matrix before discarding its zero rows.
  have h := transported_observe (completeEmbedding e) (zeroBlock (τ:=Outside e) (A^(m+1))) v y 1
  simp only [pow_one] at h
  rw [h,zeroBlock_observe]
  simp only [completeEmbedding_inl]

end Complement
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: SeparatorLayout.lean -/

/-! An explicit coordinate layout of the separator. Equal strides divisible
by N (larger than every chain) make the order and residues elementary. All
unused coordinates are isolated padding, so their positive-power observations
are zero. The dimension is determined before Q, R or a norm tolerance.
Uncompiled proof-body source. -/
noncomputable section
open scoped Matrix BigOperators ComplexOrder
namespace PositiveInvariantSubspace.LJW
namespace SeparatorData
variable {d b K : ℕ} (P : SeparatorData d b K)

def stride (N : ℕ) : ℕ := N*(P.H+1)
def afterChains (N : ℕ) : ℕ := d+P.stride N*K
def offset (N : ℕ) : ℕ := P.afterChains N+P.pad+(N-1)+N
def dimension (N : ℕ) : ℕ := P.offset N+b

def position (N : ℕ) : P.Vertex→ℕ
  | Sum.inl i=> i.val
  | Sum.inr (Sum.inl a)=> d+P.stride N*a.1.val+a.2.val
  | Sum.inr (Sum.inr (Sum.inl i))=> P.offset N+i.val
  | Sum.inr (Sum.inr (Sum.inr i))=> P.afterChains N+i.val

@[simp] theorem position_old (N : ℕ) (i : Fin d) : P.position N (P.oldV i)=i.val := rfl
@[simp] theorem position_internal (N : ℕ) (a : Internal P.len) :
    P.position N (P.intV a)=d+P.stride N*a.1.val+a.2.val := rfl
@[simp] theorem position_new (N : ℕ) (i : Fin b) : P.position N (P.newV i)=P.offset N+i.val := rfl
@[simp] theorem position_pad (N : ℕ) (i : Fin P.pad) : P.position N (P.padV i)=P.afterChains N+i.val := rfl

theorem stride_gt (N : ℕ) (hN : 0< N) (i : Fin K) : P.len i< P.stride N := by
  have h := Nat.mul_le_mul_right (P.H+1) (show 1≤ N by omega)
  simp only [one_mul] at h
  exact (Nat.lt_succ_of_le (P.len_le i)).trans_le h

theorem internal_interval (N : ℕ) (hN : 0< N) (a : Internal P.len) :
    d+P.stride N*a.1.val≤ P.position N (P.intV a) ∧
    P.position N (P.intV a)< d+P.stride N*(a.1.val+1) := by
  have ha := a.2.isLt
  have hs := P.stride_gt N hN a.1
  rw [position_internal,Nat.mul_succ]
  omega

theorem internal_global (N : ℕ) (hN : 0< N) (a : Internal P.len) :
    d≤ P.position N (P.intV a) ∧ P.position N (P.intV a)< P.afterChains N := by
  obtain ⟨hl,hu⟩ := P.internal_interval N hN a
  have h := Nat.mul_le_mul_left (P.stride N) (show a.1.val+1≤ K by have := a.1.isLt; omega)
  unfold afterChains
  omega

theorem layout_offset_ge (N : ℕ) : P.afterChains N+P.pad≤ P.offset N := by
  unfold offset; omega

theorem position_bounds (N : ℕ) (hN : 0< N) (v : P.Vertex) : P.position N v< P.dimension N := by
  have h0 : d≤ P.afterChains N := by unfold afterChains; omega
  have h1 := P.layout_offset_ge N
  have hb := P.hb
  rcases v with i|i
  · change i.val< P.offset N+b
    have := i.isLt; omega
  · rcases i with a|i
    · change P.position N (P.intV a)< P.offset N+b
      have := (P.internal_global N hN a).2; omega
    · rcases i with j|j
      · change P.offset N+j.val< P.offset N+b
        have := j.isLt; omega
      · change P.afterChains N+j.val< P.offset N+b
        have := j.isLt; omega

/-- Different chain intervals are disjoint, including the dependent length
case. Within a chain the position recovers the internal index. -/
theorem internal_position_injective (N : ℕ) (hN : 0< N) (a c : Internal P.len)
    (he : P.position N (P.intV a)=P.position N (P.intV c)) : a=c := by
  have ha := P.internal_interval N hN a
  have hc := P.internal_interval N hN c
  have heq : a.1=c.1 := by
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hm := Nat.mul_le_mul_left (P.stride N) (show a.1.val+1≤ c.1.val by omega)
      omega
    · have hm := Nat.mul_le_mul_left (P.stride N) (show c.1.val+1≤ a.1.val by omega)
      omega
  rcases a with ⟨i,a⟩
  rcases c with ⟨j,c⟩
  change i=j at heq
  subst j
  have hj : a=c := by
    apply Fin.ext
    simp only [position_internal] at he
    omega
  subst c
  rfl

/-- Positions give a genuine embedding of every old, internal, new and
original padding vertex. The later complement fills all remaining slots. -/
theorem position_injective (N : ℕ) (hN : 0< N) : Function.Injective (P.position N) := by
  intro x y h
  have hd : d≤ P.afterChains N := by unfold afterChains; omega
  have ho := P.layout_offset_ge N
  rcases x with i|x
  · rcases y with j|y
    · exact congrArg Sum.inl (Fin.ext h)
    · rcases y with a|y
      · have ha := P.internal_global N hN a
        change i.val=P.position N (P.intV a) at h
        have := i.isLt; omega
      · rcases y with j|j
        · change i.val=P.offset N+j.val at h
          have := i.isLt; omega
        · change i.val=P.afterChains N+j.val at h
          have := i.isLt; omega
  · rcases x with a|x
    · have ha := P.internal_global N hN a
      rcases y with j|y
      · change P.position N (P.intV a)=j.val at h
        have := j.isLt; omega
      · rcases y with c|y
        · exact congrArg (fun t=> P.intV t) (P.internal_position_injective N hN a c h)
        · rcases y with j|j
          · change P.position N (P.intV a)=P.offset N+j.val at h
            omega
          · change P.position N (P.intV a)=P.afterChains N+j.val at h
            omega
    · rcases x with i|i
      · rcases y with j|y
        · change P.offset N+i.val=j.val at h
          have := j.isLt; omega
        · rcases y with c|y
          · have hc := P.internal_global N hN c
            change P.offset N+i.val=P.position N (P.intV c) at h
            omega
          · rcases y with j|j
            · have he : i=j := by
                apply Fin.ext
                change P.offset N+i.val=P.offset N+j.val at h
                omega
              exact congrArg (fun t=> P.newV t) he
            · change P.offset N+i.val=P.afterChains N+j.val at h
              have := j.isLt; omega
      · rcases y with j|y
        · change P.afterChains N+i.val=j.val at h
          have := j.isLt; omega
        · rcases y with c|y
          · have hc := P.internal_global N hN c
            change P.afterChains N+i.val=P.position N (P.intV c) at h
            omega
          · rcases y with j|j
            · change P.afterChains N+i.val=P.offset N+j.val at h
              have := i.isLt; omega
            · have he : i=j := by
                apply Fin.ext
                change P.afterChains N+i.val=P.afterChains N+j.val at h
                omega
              exact congrArg (fun t=> P.padV t) he

def layoutEmbedding (N : ℕ) (hN : 0< N) : P.Vertex↪Fin (P.dimension N) where
  toFun i:=⟨P.position N i,P.position_bounds N hN i⟩
  inj' := fun _ _ h=> P.position_injective N hN (congrArg Fin.val h)

def coordinateMatrix (N : ℕ) (hN : 0< N) : SquareMatrix (P.dimension N) :=
  paddedMatrix (P.layoutEmbedding N hN) P.matrix

/-- All positive powers of the actual coordinate matrix have the transfer
computed on the graph. This also handles arbitrary values on the unused
coordinates: they have zero action, not zero input by assumption. -/
theorem coordinate_observe (N : ℕ) (hN : 0< N) (v y : Fin (P.dimension N)→ℂ)
    (n : ℕ) (hn : 0< n) :
    (∑ i,y i*((P.coordinateMatrix N hN)^n *ᵥ v) i)=
    ∑ i,y (P.layoutEmbedding N hN i)*(P.matrix^n *ᵥ (fun j=> v (P.layoutEmbedding N hN j))) i :=
  paddedMatrix_observe (P.layoutEmbedding N hN) P.matrix v y n hn

/-- The offset is divisible by N when the old dimension is one modulo N
and the original padding count is a multiple of N. -/
theorem offset_dvd (N : ℕ) (hN : 0< N) (hd : N∣d-1) (hp : N∣P.pad) : N∣P.offset N := by
  have hs : N∣P.stride N*K := by
    unfold stride
    exact dvd_mul_of_dvd_left (dvd_mul_right N (P.H+1)) K
  have he : P.offset N=(d-1)+P.stride N*K+P.pad+N+N := by
    unfold offset afterChains
    have := P.hd; omega
  rw [he]
  exact dvd_add (dvd_add (dvd_add (dvd_add hd hs) hp) (dvd_refl N)) (dvd_refl N)

theorem layout_dimension_mod (N : ℕ) (hN : 0< N) (hd : N∣d-1) (hb : Nat.ModEq N b 1)
    (hp : N∣P.pad) : Nat.ModEq N (P.dimension N) 1 := by
  have ho := (P.offset_dvd N hN hd hp).modEq_zero_nat
  unfold dimension
  simpa using ho.add hb

/-- Every internal edge advances the residue by one, including the gap at
entry to a chain. A gap is allowed; an edge with a wrong color is not. -/
theorem internal_edge_order (N : ℕ) (hN : 0< N) (a : Internal P.len) :
    P.position N (P.prev a)< P.position N (P.intV a) := by
  unfold prev
  by_cases ha : a.2.val=0
  · simp [ha,position_internal,lastOld]
    have := P.hd; omega
  · simp [ha,position_internal]
    omega

theorem internal_edge_mod (N : ℕ) (a : Internal P.len) :
    Nat.ModEq N (P.position N (P.intV a)) (P.position N (P.prev a)+1) := by
  unfold prev
  by_cases ha : a.2.val=0
  · simp only [dif_pos ha,position_old,lastOld,position_internal,ha,add_zero]
    have hd : d-1+1=d := by have := P.hd; omega
    rw [hd]
    have hs : N∣P.stride N*a.1.val := by
      unfold stride
      exact dvd_mul_of_dvd_left (dvd_mul_right N (P.H+1)) _
    simpa using (Nat.ModEq.refl (n:=N) d).add hs.modEq_zero_nat
  · simp only [dif_neg ha,position_internal]
    have he : d+P.stride N*a.1.val+(a.2.val-1)+1=d+P.stride N*a.1.val+a.2.val := by omega
    rw [he]

theorem exit_edge_order (N : ℕ) (hN : 0< N) (i : Fin K) :
    P.position N (P.intV (P.lastInternal i))< P.position N (P.newV P.firstNew) := by
  have hi := (P.internal_global N hN (P.lastInternal i)).2
  have ho := P.layout_offset_ge N
  simp only [position_new,firstNew,add_zero]
  omega

theorem exit_edge_mod (N : ℕ) (hN : 0< N) (hd : N∣d-1) (hp : N∣P.pad)
    (hL : ∀ i,N∣P.len i) (i : Fin K) :
    Nat.ModEq N (P.position N (P.newV P.firstNew)) (P.position N (P.intV (P.lastInternal i))+1) := by
  have hs : N∣P.stride N*i.val := by
    unfold stride
    exact dvd_mul_of_dvd_left (dvd_mul_right N (P.H+1)) _
  have he : P.position N (P.intV (P.lastInternal i))+1=(d-1)+P.stride N*i.val+P.len i := by
    simp only [position_internal,lastInternal]
    have := P.hd
    have := P.len_ge i
    omega
  simp only [position_new,firstNew,add_zero]
  rw [he]
  exact (P.offset_dvd N hN hd hp).modEq_zero_nat.trans
    (dvd_add (dvd_add hd hs) (hL i)).modEq_zero_nat.symm

/-- An edge exiting the chain is from an actual terminal internal vertex. -/
theorem exitRow_support (j : P.Vertex) (h : P.exitRow j≠0) :
    ∃ i : Fin K,j=P.intV (P.lastInternal i) := by
  classical
  by_contra! hn
  apply h
  unfold exitRow
  exact Finset.sum_eq_zero (fun i _=> by simp [pointRow,hn i])

/-- Every nonzero entry of the actual graph advances the coordinate order
and color, obtained by exhaustive cases on the explicit row definition. -/
theorem edge_order_and_mod (N : ℕ) (hN : 0< N) (hd : N∣d-1) (hp : N∣P.pad)
    (hL : ∀ i,N∣P.len i) (hA : LowerWidth P.A 1) (hB : LowerWidth P.B 1)
    (gA : GradedWidth P.A N 1) (gB : GradedWidth P.B N 1)
    (i j : P.Vertex) (h : P.matrix i j≠0) :
    P.position N j< P.position N i ∧ Nat.ModEq N (P.position N i) (P.position N j+1) := by
  classical
  rcases i with i|i
  · rcases j with j|j
    · change P.A i j≠0 at h
      change j.val< i.val ∧ Nat.ModEq N i.val (j.val+1)
      exact ⟨by by_contra! hn; exact h (hA i j (by omega)),gA i j h⟩
    · exact False.elim (h rfl)
  · rcases i with a|i
    · change pointRow (P.prev a) (P.edge a.1 a.2.val) j≠0 at h
      have hj : j=P.prev a := by by_contra hn; exact h (by simp [pointRow,hn])
      subst j
      exact ⟨P.internal_edge_order N hN a,P.internal_edge_mod N a⟩
    · rcases i with i|i
      · change P.newRow i j+(if i=P.firstNew then P.exitRow j else 0)≠0 at h
        by_cases hn : P.newRow i j=0
        · have hi : i=P.firstNew := by by_contra hi; exact h (by simp [hn,hi])
          have he : P.exitRow j≠0 := by intro hz; exact h (by rw [hn, hz, ite_self, add_zero])
          obtain ⟨l,rfl⟩ := P.exitRow_support j he
          subst i
          exact ⟨P.exit_edge_order N hN l,P.exit_edge_mod N hN hd hp hL l⟩
        · rcases j with j|j
          · exact False.elim (hn rfl)
          · rcases j with a|j
            · exact False.elim (hn rfl)
            · rcases j with j|j
              · change P.B i j≠0 at hn
                have hlt : j.val< i.val := by by_contra! hz; exact hn (hB i j (by omega))
                change P.offset N+j.val< P.offset N+i.val ∧
                  Nat.ModEq N (P.offset N+i.val) (P.offset N+j.val+1)
                exact ⟨by omega,by simpa only [Nat.add_assoc] using (gB i j hn).add_left (P.offset N)⟩
              · exact False.elim (hn rfl)
      · exact False.elim (h rfl)

theorem coordinate_lower_graded (N : ℕ) (hN : 0< N) (hd : N∣d-1) (hp : N∣P.pad)
    (hL : ∀ i,N∣P.len i) (hA : LowerWidth P.A 1) (hB : LowerWidth P.B 1)
    (gA : GradedWidth P.A N 1) (gB : GradedWidth P.B N 1) :
    LowerWidth (P.coordinateMatrix N hN) 1 ∧ GradedWidth (P.coordinateMatrix N hN) N 1 := by
  have he (i j : Fin (P.dimension N)) (h : P.coordinateMatrix N hN i j≠0) :
      j.val< i.val ∧ Nat.ModEq N i.val (j.val+1) := by
    obtain ⟨a,c,rfl,rfl,hac⟩ := paddedMatrix_support (P.layoutEmbedding N hN) P.matrix i j h
    exact P.edge_order_and_mod N hN hd hp hL hA hB gA gB a c hac
  refine ⟨?_,fun i j h=>(he i j h).2⟩
  intro i j h
  by_contra hn
  have := (he i j hn).1
  omega

end SeparatorData
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: SeparatorPerturbation.lean -/

/-! Restore the entire first subdiagonal by a single positive perturbation,
with the true common endpoint norm. In particular, when both tests are in
weighted L¹ the loss contains the least-cell-weight factor; one must not use
an unweighted Hilbert pairing estimate on these tests. No fixed vector or
functional is used to choose the perturbation. Uncompiled source. -/
noncomputable section
open scoped Matrix BigOperators ComplexOrder
namespace PositiveInvariantSubspace.LJW

/-- Unit forward shift in the actual coordinate order. -/
def forwardShift (D : ℕ) : SquareMatrix D :=
  fun i j => if i.val = j.val+1 then 1 else 0

theorem forwardShift_positive (D : ℕ) (i j : Fin D) : 0≤ forwardShift D i j := by
  unfold forwardShift
  split <;> simp

theorem forwardShift_lower (D : ℕ) : LowerWidth (forwardShift D) 1 := by
  intro i j hij
  simp [forwardShift,show i.val≠j.val+1 by omega]

theorem forwardShift_graded (D N : ℕ) : GradedWidth (forwardShift D) N 1 := by
  intro i j h
  by_cases he : i.val=j.val+1
  · rw [he]
  · exact False.elim (h (by simp [forwardShift,he]))

theorem forwardShift_entry (D : ℕ) (i j : Fin D) : ‖forwardShift D i j‖≤1 := by
  unfold forwardShift
  split <;> simp

/-- Use the arbitrary fixed physical weights, not the unweighted norm. -/
def endpointEntryFactor {D : ℕ} (w : Fin D→ℝ) (ω : ℝ) : ℝ :=
  max (D:ℝ) ((∑ i,w i)/ω)

theorem endpointEntryFactor_nonneg {D : ℕ} (w : Fin D→ℝ) (ω : ℝ) :
    0≤ endpointEntryFactor w ω := (Nat.cast_nonneg D).trans (le_max_left _ _)

theorem forwardShift_endpoint {D : ℕ} (w : Fin D→ℝ) (ω : ℝ) (hω : 0<ω)
    (hw : ∀ i,ω≤ w i) : EndpointBound w (forwardShift D) (endpointEntryFactor w ω) := by
  simpa [endpointEntryFactor] using endpoint_uniform_entries w ω hω hw
    (forwardShift D) 1 zero_le_one (forwardShift_entry D)

def restoreMatrix {D : ℕ} (A : SquareMatrix D) (κ : ℝ) : SquareMatrix D :=
  A+(κ:ℂ) • forwardShift D

theorem restoreMatrix_diff {D : ℕ} (A : SquareMatrix D) (κ : ℝ) :
    restoreMatrix A κ-A=(κ:ℂ) • forwardShift D := by
  unfold restoreMatrix
  abel

theorem restoreMatrix_admissible {D N : ℕ} (A : SquareMatrix D) (κ : ℝ) (hκ : 0<κ)
    (hA : ∀ i j,0≤ A i j) (hl : LowerWidth A 1) (hg : GradedWidth A N 1) :
    (∀ i j,0≤ restoreMatrix A κ i j) ∧ LowerWidth (restoreMatrix A κ) 1 ∧
    GradedWidth (restoreMatrix A κ) N 1 ∧
    (∀ i j : Fin D,i.val=j.val+1 → 0< restoreMatrix A κ i j) := by
  have hκc : (0:ℂ)<(κ:ℂ) := by exact_mod_cast hκ
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    exact add_nonneg (hA i j) (mul_nonneg hκc.le (forwardShift_positive D i j))
  · intro i j hij
    simp [restoreMatrix,hl i j hij,forwardShift_lower D i j hij]
  · intro i j hij
    by_contra hn
    have hz : A i j=0 := by by_contra hh; exact hn (hg i j hh)
    have hs : forwardShift D i j=0 := by
      by_contra hh; exact hn (forwardShift_graded D N i j hh)
    exact hij (by simp [restoreMatrix,hz,hs])
  · intro i j hij
    have h := add_lt_add_of_le_of_lt (hA i j) hκc
    simpa [restoreMatrix,forwardShift,hij] using h

/-- The perturbation has a uniform bound simultaneously at both endpoints;
its size is chosen after all finite geometry and weights are fixed. -/
theorem restoreMatrix_endpoint {D : ℕ} (A : SquareMatrix D) (w : Fin D→ℝ)
    (ω M ε : ℝ) (hω : 0<ω) (hw : ∀ i,ω≤ w i)
    (hA : EndpointBound w A M) (hε : 0<ε) :
    ∃ κ : ℝ,0<κ ∧ EndpointBound w (restoreMatrix A κ-A) ε ∧
      EndpointBound w (restoreMatrix A κ) (M+ε) := by
  let C := endpointEntryFactor w ω
  have hC : 0≤ C := endpointEntryFactor_nonneg w ω
  let κ := ε/(C+1)
  have hκ : 0<κ := div_pos hε (by linarith)
  have he : κ*C≤ε := by
    calc
      _≤κ*(C+1) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
      _=ε := by dsimp [κ]; field_simp [show C+1≠0 by linarith]
  have hshift := endpoint_smul w (forwardShift D) (κ:ℂ) C (forwardShift_endpoint w ω hω hw)
  rw [Complex.norm_real,Real.norm_of_nonneg hκ.le] at hshift
  have hs := endpoint_mono (fun i=> hω.le.trans (hw i)) hshift he
  refine ⟨κ,hκ,?_,?_⟩
  · rw [restoreMatrix_diff]
    exact hs
  · exact endpoint_add w (fun i=> hω.le.trans (hw i)) _ _ _ _ hA hs

/-- Exact linearity of the actual weighted pairing in the matrix. -/
theorem rawPair_matrix_sub {ι : Type*} [Fintype ι]
    (w : ι→ℝ) (A B : Matrix ι ι ℂ) (v u : ι→ℂ) :
    rawPair w ((A-B) *ᵥ v) u = rawPair w (A *ᵥ v) u-rawPair w (B *ᵥ v) u := by
  simp only [rawPair,Matrix.mulVec_apply_eq_sum,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib,mul_sub]

/-- A uniform estimate on the change of any retained observation. This
applies to every power in the prescribed finite window. -/
theorem rawPair_power_difference {D : ℕ} (w : Fin D→ℝ) (ω ε : ℝ)
    (hω : 0<ω) (hw : ∀ i,ω≤ w i) (A B : SquareMatrix D)
    (hA : EndpointBound w A 1) (hB : EndpointBound w B 1)
    (he : EndpointBound w (A-B) ε) (v u : Fin D→ℂ) (V W : ℝ)
    (hv : rawL1 w v≤ V) (hu : rawL1 w u≤ W) (n : ℕ) :
    ‖rawPair w (A^n *ᵥ v) u-rawPair w (B^n *ᵥ v) u‖≤
      (n:ℝ)*ε*V*W/ω := by
  have hwn : ∀ i,0≤ w i := fun i=> hω.le.trans (hw i)
  have hvn : 0≤ rawL1 w v := Finset.sum_nonneg (fun i _=> mul_nonneg (hwn i) (norm_nonneg _))
  have hun : 0≤ rawL1 w u := Finset.sum_nonneg (fun i _=> mul_nonneg (hwn i) (norm_nonneg _))
  rw [←rawPair_matrix_sub]
  have hpow := endpoint_pow_sub w hwn A B hA hB ε he n
  refine (endpoint_pair_bound w ω hω hw _ _ hpow v u).trans ?_
  apply div_le_div_of_nonneg_right _ hω.le
  exact mul_le_mul (mul_le_mul_of_nonneg_left hv hpow.1) hu hun
    (mul_nonneg hpow.1 (hvn.trans hv))

/-- The strict admissibility patch preserves an already established full
physical Reach estimate. The admissible test family can include all k and
all grade sectors. The single κ and the resulting matrix are independent of
which test or retained power is chosen. No rank or subspace assertion. -/
theorem restore_uniform_reach {D N : ℕ} (A : SquareMatrix D)
    (w : Fin D→ℝ) (ω M δ μ V W : ℝ) (hω : 0<ω) (hw : ∀ i,ω≤ w i)
    (hM : M<1) (hδ : 0<δ) (hμ : 0<μ) (hV : 0≤ V) (hW : 0≤ W)
    (hA : EndpointBound w A M) (hp : ∀ i j,0≤ A i j)
    (hl : LowerWidth A 1) (hg : GradedWidth A N 1)
    (Test : ℕ→(Fin D→ℂ)→(Fin D→ℂ)→Prop) (Lmin : ℕ)
    (hReach : ∀ k v u,Test k v u → rawL1 w v≤ V ∧ rawL1 w u≤ W ∧
      ∃ n : Fin D,k∣n.val ∧ Lmin≤ n.val ∧ μ≤‖rawPair w (A^n.val *ᵥ v) u‖) :
    ∃ (S : SquareMatrix D) (M' : ℝ), M'<1 ∧ EndpointBound w S M' ∧
      EndpointBound w (S-A) δ ∧ (∀ i j,A i j≤ S i j) ∧ (∀ i j,0≤ S i j) ∧
      LowerWidth S 1 ∧ GradedWidth S N 1 ∧
      (∀ i j : Fin D,i.val=j.val+1 → 0< S i j) ∧ S^D=0 ∧
      ∀ k v u,Test k v u → ∃ n : Fin D,k∣n.val ∧ Lmin≤ n.val ∧
        μ/2≤‖rawPair w (S^n.val *ᵥ v) u‖ := by
  let C : ℝ := (D:ℝ)*V*W/ω
  have hC : 0≤ C := by dsimp [C]; positivity
  let ε := min ((1-M)/2) (min δ (μ/(2*(C+1))))
  have hε : 0<ε := by
    dsimp [ε]
    exact lt_min (by linarith) (lt_min hδ (div_pos hμ (by linarith)))
  have heM : ε≤(1-M)/2 := min_le_left _ _
  have heδ : ε≤δ := (min_le_right _ _).trans (min_le_left _ _)
  have heμ : ε≤μ/(2*(C+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hb : ε*C≤μ/2 := by
    have hd : 0<2*(C+1) := by linarith
    have hh := (le_div_iff₀ hd).mp heμ
    have hh' : ε*C≤ε*(C+1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith only [hh,hh',show ε*(2*(C+1))=2*(ε*(C+1)) by ring]
  obtain ⟨κ,hκ,hdiff,hS⟩ := restoreMatrix_endpoint A w ω M ε hω hw hA hε
  let S := restoreMatrix A κ
  have hM' : M+ε<1 := by linarith
  have hwn : ∀ i,0≤ w i := fun i=> hω.le.trans (hw i)
  obtain ⟨hpos,hlS,hgS,hsub⟩ := restoreMatrix_admissible A κ hκ hp hl hg
  have hdom : ∀ i j,A i j≤ S i j := by
    intro i j
    have hc : (0:ℂ)≤(κ:ℂ) := by exact_mod_cast hκ.le
    change A i j≤ A i j+(κ:ℂ)*forwardShift D i j
    exact le_add_of_nonneg_right (mul_nonneg hc (forwardShift_positive D i j))
  refine ⟨S,M+ε,hM',hS,endpoint_mono hwn hdiff heδ,hdom,hpos,hlS,hgS,hsub,
    rawLower_nilpotent S hlS,?_⟩
  intro k v u ht
  obtain ⟨hv,hu,n,hkn,hln,hn⟩ := hReach k v u ht
  have herror := rawPair_power_difference w ω ε hω hw S A
    (endpoint_mono hwn hS hM'.le) (endpoint_mono hwn hA hM.le) hdiff v u V W hv hu n.val
  have hdn : (n.val:ℝ)≤ D := by exact_mod_cast n.isLt.le
  have hb' : (n.val:ℝ)*ε*V*W/ω≤ε*C := by
    dsimp [C]
    rw [show ε*((D:ℝ)*V*W/ω)=((D:ℝ)*ε*V*W)/ω by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdn hε.le) hV) hW) hω.le
  have herror' := herror.trans (hb'.trans hb)
  let z := rawPair w (S^n.val *ᵥ v) u
  let z₀ := rawPair w (A^n.val *ᵥ v) u
  have htri : ‖z₀‖≤‖z‖+‖z-z₀‖ := by
    calc
      ‖z₀‖=‖z-(z-z₀)‖ := by rw [sub_sub_cancel]
      _≤‖z‖+‖z-z₀‖ := norm_sub_le _ _
  change μ≤‖z₀‖ at hn
  change ‖z-z₀‖≤μ/2 at herror'
  refine ⟨n,hkn,hln,?_⟩
  change μ/2≤‖z‖
  linarith

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: SeparatorPhysical.lean -/

/-! The actual physical separator, with the two original end blocks unchanged
and only the chain edges divided by R.  All reindexing and norm estimates
are on the full matrix with the specified physical cell weights.  This is
uncompiled proof-body source. -/
noncomputable section
open scoped Matrix BigOperators ComplexOrder
namespace PositiveInvariantSubspace.LJW

section PaddedLinear
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem paddedMatrix_add (e : ι↪κ) (A B : Matrix ι ι ℂ) :
    paddedMatrix e (A+B)=paddedMatrix e A+paddedMatrix e B := by
  classical
  ext i j
  obtain ⟨a,rfl⟩ := (completeEmbedding e).surjective i
  obtain ⟨b,rfl⟩ := (completeEmbedding e).surjective j
  rcases a with a|a <;> rcases b with b|b <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, paddedMatrix, transported_apply, zeroBlock, add_zero, smul_zero]

theorem paddedMatrix_smul (e : ι↪κ) (c : ℂ) (A : Matrix ι ι ℂ) :
    paddedMatrix e (c • A)=c • paddedMatrix e A := by
  classical
  ext i j
  obtain ⟨a,rfl⟩ := (completeEmbedding e).surjective i
  obtain ⟨b,rfl⟩ := (completeEmbedding e).surjective j
  rcases a with a|a <;> rcases b with b|b <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, paddedMatrix, transported_apply, zeroBlock, add_zero, smul_zero]

theorem paddedMatrix_positive (e : ι↪κ) (A : Matrix ι ι ℂ)
    (hA : ∀ i j,0≤ A i j) (i j : κ) : 0≤ paddedMatrix e A i j := by
  by_cases h : paddedMatrix e A i j=0
  · rw [h]
  · obtain ⟨a,b,rfl,rfl,_⟩ := paddedMatrix_support e A i j h
    rw [paddedMatrix_apply]
    exact hA a b

theorem paddedMatrix_entry_bound (e : ι↪κ) (A : Matrix ι ι ℂ) (C : ℝ)
    (hC : 0≤ C) (hA : ∀ i j,‖A i j‖≤ C) (i j : κ) : ‖paddedMatrix e A i j‖≤ C := by
  by_cases h : paddedMatrix e A i j=0
  · simpa [h] using hC
  · obtain ⟨a,b,rfl,rfl,_⟩ := paddedMatrix_support e A i j h
    rw [paddedMatrix_apply]
    exact hA a b

/-- Extending by an actual zero block preserves both endpoint bounds on
the enlarged space, with no condition on the fresh weights other than
nonnegativity. -/
theorem paddedMatrix_endpoint (e : ι↪κ) (w : κ→ℝ) (hw : ∀ j,0≤ w j)
    (A : Matrix ι ι ℂ) (M : ℝ) (hA : EndpointBound (fun i=> w (e i)) A M) :
    EndpointBound w (paddedMatrix e A) M := by
  classical
  refine ⟨hA.1,?_,?_⟩
  · intro i
    obtain ⟨a,rfl⟩ := (completeEmbedding e).surjective i
    rw [←(completeEmbedding e).sum_comp (fun j=>‖paddedMatrix e A (completeEmbedding e a) j‖)]
    rcases a with a|a
    · simp only [paddedMatrix,transported_apply,Fintype.sum_sum_type,zeroBlock]
      simpa using! hA.2.1 a
    · simp only [paddedMatrix,transported_apply,Fintype.sum_sum_type,zeroBlock]
      simpa using! hA.1
  · intro j
    obtain ⟨a,rfl⟩ := (completeEmbedding e).surjective j
    rw [←(completeEmbedding e).sum_comp (fun i=> w i*‖paddedMatrix e A i (completeEmbedding e a)‖)]
    rcases a with a|a
    · simp only [paddedMatrix,transported_apply,Fintype.sum_sum_type,zeroBlock]
      simpa using! hA.2.2 a
    · simp only [paddedMatrix,transported_apply,Fintype.sum_sum_type,zeroBlock]
      simpa using!
        mul_nonneg hA.1 (hw (completeEmbedding e (Sum.inr a)))
end PaddedLinear

namespace SeparatorData
variable {d b K : ℕ} (P : SeparatorData d b K)

/-- The geometry, all coordinates, and the chain weights stay fixed when
both end blocks are scaled. -/
def scaleEnds (R : ℝ) : SeparatorData d b K where
  A := (R:ℂ) • P.A
  B := (R:ℂ) • P.B
  hd := P.hd
  hb := P.hb
  nilA := by rw [matrix_smul_power,P.nilA,smul_zero]
  nilB := by rw [matrix_smul_power,P.nilB,smul_zero]
  len := P.len
  len_ge := P.len_ge
  H := P.H
  len_le := P.len_le
  Q := P.Q
  pad := P.pad

/-- Change Q without changing any dimension or coordinate. -/
def withQ (Q : ℝ) : SeparatorData d b K := {P with Q:=Q}

/-- The block with the two original end operators and zero everywhere else. -/
def blockGraph : Matrix P.Vertex P.Vertex ℂ := fun i =>
  match i with
  | Sum.inl j => P.oldRow j
  | Sum.inr (Sum.inr (Sum.inl j)) => P.newRow j
  | _ => fun _=>0

/-- Exactly the separator edges; no contribution from either end block. -/
def chainGraph : Matrix P.Vertex P.Vertex ℂ := fun i =>
  match i with
  | Sum.inr (Sum.inl a) => pointRow (P.prev a) (P.edge a.1 a.2.val)
  | Sum.inr (Sum.inr (Sum.inl j)) => if j=P.firstNew then P.exitRow else fun _=>0
  | _ => fun _=>0

theorem matrix_decompose : P.matrix=P.blockGraph+P.chainGraph := by
  ext i j
  rcases i with i|i
  · simp [matrix,blockGraph,chainGraph]
  · rcases i with a|i
    · simp [matrix,blockGraph,chainGraph]
    · rcases i with i|i <;> simp [matrix,blockGraph,chainGraph] <;>
        split_ifs <;> simp_all

theorem blockGraph_scale (R : ℝ) : (P.scaleEnds R).blockGraph=(R:ℂ) • P.blockGraph := by
  ext i j
  rcases i with i|i
  · rcases j with j|j <;> simp [blockGraph,oldRow,scaleEnds]
  · rcases i with a|i
    · exact (mul_zero (R : ℂ)).symm
    · rcases i with i|i
      · rcases j with j|j
        · simp [blockGraph,newRow,scaleEnds]
        · rcases j with a|j
          · simp [blockGraph,newRow,scaleEnds]
          · rcases j with j|j <;> simp [blockGraph,newRow,scaleEnds]
      · exact (mul_zero (R : ℂ)).symm

theorem chainGraph_scale (R : ℝ) : (P.scaleEnds R).chainGraph=P.chainGraph := by
  ext i j
  rcases i with i | a | i | i <;> simp only [chainGraph] <;> rfl

theorem blockGraph_positive (hA : ∀ i j,0≤ P.A i j) (hB : ∀ i j,0≤ P.B i j) :
    ∀ i j,0≤ P.blockGraph i j := by
  intro i j
  rcases i with i|i
  · rcases j with j|j <;> simp [blockGraph,oldRow,hA]
  · rcases i with a|i
    · simp [blockGraph]
    · rcases i with i|i
      · rcases j with j|j
        · simp [blockGraph,newRow]
        · rcases j with a|j
          · simp [blockGraph,newRow]
          · rcases j with j|j <;> simp [blockGraph,newRow,hB]
      · simp [blockGraph]

theorem edge_positive (hQ : 0≤ P.Q) (i : Fin K) (j : ℕ) : 0≤ P.edge i j := by
  unfold edge
  exact_mod_cast (pow_nonneg hQ (chainExponent P.H (P.len i) j))

theorem chainGraph_positive (hQ : 0≤ P.Q) : ∀ i j,0≤ P.chainGraph i j := by
  intro i j
  rcases i with i|i
  · simp [chainGraph]
  · rcases i with a|i
    · simp only [chainGraph,pointRow]
      split <;> simp [edge_positive P hQ]
    · rcases i with i|i
      · simp only [chainGraph]
        split_ifs
        · unfold exitRow
          apply Finset.sum_nonneg
          intro l _
          unfold pointRow
          split <;> simp [edge_positive P hQ]
        · simp
      · simp [chainGraph]

theorem edge_norm_le (hQ : 1≤ P.Q) (i : Fin K) (j : ℕ) : ‖P.edge i j‖≤ P.Q^P.H := by
  have hL := P.len_ge i
  have hH := P.len_le i
  have he : chainExponent P.H (P.len i) j≤ P.H := by
    unfold chainExponent
    split <;> omega
  rw [edge,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_right₀ hQ he

/-- Even if several exits meet the first new coordinate, each entry is
bounded by (K+1)Q^H. The bound includes every padding coordinate. -/
theorem chainGraph_entry_bound (hQ : 1≤ P.Q) (i j : P.Vertex) :
    ‖P.chainGraph i j‖≤((K:ℝ)+1)*P.Q^P.H := by
  have hpow : 0≤ P.Q^P.H := by positivity
  have hsmall : P.Q^P.H≤((K:ℝ)+1)*P.Q^P.H := by
    simpa using mul_le_mul_of_nonneg_right (show (1:ℝ)≤(K:ℝ)+1 by simp) hpow
  have hpoint (a : P.Vertex) (l : Fin K) (n : ℕ) :
      ‖pointRow a (P.edge l n) j‖≤ P.Q^P.H := by
    unfold pointRow
    split
    · exact P.edge_norm_le hQ l n
    · simpa using hpow
  rcases i with i|i
  · simpa [chainGraph] using mul_nonneg (by positivity : 0≤(K:ℝ)+1) hpow
  · rcases i with a|i
    · exact (hpoint _ _ _).trans hsmall
    · rcases i with i|i
      · simp only [chainGraph]
        split_ifs
        · unfold exitRow
          calc
            _≤∑ l : Fin K,‖pointRow (P.intV (P.lastInternal l)) (P.edge l (P.len l-1)) j‖ := norm_sum_le _ _
            _≤∑ _l : Fin K,P.Q^P.H := Finset.sum_le_sum (fun l _=> hpoint _ l _)
            _=(K:ℝ)*P.Q^P.H := by simp
            _≤_ := mul_le_mul_of_nonneg_right (by linarith) hpow
        · simpa using mul_nonneg (by positivity : 0≤(K:ℝ)+1) hpow
      · simpa [chainGraph] using mul_nonneg (by positivity : 0≤(K:ℝ)+1) hpow

/-- The physical zero-chain comparison matrix in the genuine Fin space. -/
def baseMatrix (N : ℕ) (hN : 0< N) : SquareMatrix (P.dimension N) :=
  paddedMatrix (P.layoutEmbedding N hN) P.blockGraph

def chainMatrix (N : ℕ) (hN : 0< N) : SquareMatrix (P.dimension N) :=
  paddedMatrix (P.layoutEmbedding N hN) P.chainGraph

/-- All old and new coordinates retain their entries, and every extra
chain edge is of size Q^e/R. -/
def physicalMatrix (N : ℕ) (hN : 0< N) (R : ℝ) : SquareMatrix (P.dimension N) :=
  ((R⁻¹:ℝ):ℂ) • (P.scaleEnds R).coordinateMatrix N hN

theorem physical_decompose (N : ℕ) (hN : 0< N) (R : ℝ) (hR : 0< R) :
    P.physicalMatrix N hN R=P.baseMatrix N hN+((R⁻¹:ℝ):ℂ) • P.chainMatrix N hN := by
  have he : ((R⁻¹:ℝ):ℂ)*(R:ℂ)=1 := by
    exact_mod_cast inv_mul_cancel₀ hR.ne'
  unfold physicalMatrix coordinateMatrix baseMatrix chainMatrix
  rw [matrix_decompose,paddedMatrix_add,blockGraph_scale,chainGraph_scale]
  let e : P.Vertex ↪ Fin (P.dimension N) := (P.scaleEnds R).layoutEmbedding N hN
  have heq : e = P.layoutEmbedding N hN := by
    ext i
    rcases i with i | a | i | i <;> rfl
  change ((R⁻¹ : ℝ) : ℂ) •
    (paddedMatrix e ((R:ℂ) • P.blockGraph) + paddedMatrix e P.chainGraph) = _
  rw [heq, paddedMatrix_smul, smul_add,smul_smul,he,one_smul]

theorem physical_positive (N : ℕ) (hN : 0< N) (R : ℝ) (hR : 0< R) (hQ : 0≤ P.Q)
    (hA : ∀ i j,0≤ P.A i j) (hB : ∀ i j,0≤ P.B i j) :
    ∀ i j,0≤ P.physicalMatrix N hN R i j := by
  intro i j
  rw [P.physical_decompose N hN R hR]
  have hr : (0:ℂ)≤((R⁻¹:ℝ):ℂ) := by exact_mod_cast inv_nonneg.mpr hR.le
  exact add_nonneg (paddedMatrix_positive _ _ (P.blockGraph_positive hA hB) i j)
    (mul_nonneg hr (paddedMatrix_positive _ _ (P.chainGraph_positive hQ) i j))

/-- Physical rescaling keeps support and therefore the exact grading. -/
theorem physical_lower_graded (N : ℕ) (hN : 0< N) (hd : N∣d-1) (hp : N∣P.pad)
    (hL : ∀ i,N∣P.len i) (hA : LowerWidth P.A 1) (hB : LowerWidth P.B 1)
    (gA : GradedWidth P.A N 1) (gB : GradedWidth P.B N 1) (R : ℝ) :
    LowerWidth (P.physicalMatrix N hN R) 1 ∧ GradedWidth (P.physicalMatrix N hN R) N 1 := by
  have hscaled (A : SquareMatrix d) (h : LowerWidth A 1) : LowerWidth ((R:ℂ) • A) 1 := by
    intro i j hij
    simp [h i j hij]
  have ha : LowerWidth (P.scaleEnds R).A 1 := hscaled P.A hA
  have hb : LowerWidth (P.scaleEnds R).B 1 := by
    intro i j hij
    change (R:ℂ)*P.B i j=0
    rw [hB i j hij,mul_zero]
  have ga : GradedWidth (P.scaleEnds R).A N 1 := by
    intro i j hij
    apply gA i j
    intro hz
    apply hij
    simp [scaleEnds,hz]
  have gb : GradedWidth (P.scaleEnds R).B N 1 := by
    intro i j hij
    apply gB i j
    intro hz
    apply hij
    simp [scaleEnds,hz]
  obtain ⟨hl,hg⟩ := (P.scaleEnds R).coordinate_lower_graded N hN hd hp hL ha hb ga gb
  refine ⟨?_,?_⟩
  · intro i j hij
    change ((R⁻¹ : ℝ) : ℂ) * (P.scaleEnds R).coordinateMatrix N hN i j = 0
    rw [hl i j hij, mul_zero]
  · intro i j hij
    apply hg i j
    intro hz
    apply hij
    change ((R⁻¹ : ℝ) : ℂ) * (P.scaleEnds R).coordinateMatrix N hN i j = 0
    rw [hz, mul_zero]

/-- True weighted Schur estimate on the chain matrix. The factor depends
on the already selected finite physical dimension and weights. -/
def chainBudget (N : ℕ) (w : Fin (P.dimension N)→ℝ) (ω : ℝ) : ℝ :=
  ((K:ℝ)+1)*P.Q^P.H*endpointEntryFactor w ω

theorem chainBudget_nonneg (N : ℕ) (w : Fin (P.dimension N)→ℝ) (ω : ℝ) (hQ : 1≤ P.Q) :
    0≤ P.chainBudget N w ω := by
  unfold chainBudget
  exact mul_nonneg (by positivity) (endpointEntryFactor_nonneg w ω)

theorem chain_endpoint (N : ℕ) (hN : 0< N) (w : Fin (P.dimension N)→ℝ) (ω : ℝ)
    (hω : 0<ω) (hw : ∀ i,ω≤ w i) (hQ : 1≤ P.Q) :
    EndpointBound w (P.chainMatrix N hN) (P.chainBudget N w ω) := by
  unfold chainBudget endpointEntryFactor
  simpa using endpoint_uniform_entries w ω hω hw (P.chainMatrix N hN)
    (((K:ℝ)+1)*P.Q^P.H) (by positivity)
    (paddedMatrix_entry_bound _ _ _ (by positivity) (P.chainGraph_entry_bound hQ))

theorem physical_close (N : ℕ) (hN : 0< N) (w : Fin (P.dimension N)→ℝ) (ω : ℝ)
    (hω : 0<ω) (hw : ∀ i,ω≤ w i) (hQ : 1≤ P.Q) (R : ℝ) (hR : 0< R) :
    EndpointBound w (P.physicalMatrix N hN R-P.baseMatrix N hN) (P.chainBudget N w ω/R) := by
  rw [P.physical_decompose N hN R hR,add_sub_cancel_left]
  have h := endpoint_smul w (P.chainMatrix N hN) ((R⁻¹:ℝ):ℂ) _
    (P.chain_endpoint N hN w ω hω hw hQ)
  rw [Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hR.le)] at h
  simpa [div_eq_mul_inv,mul_comm] using h

/-- The endpoint contraction of the unperturbed block is derived from the
actual weights on its disjoint old and new coordinates. -/
theorem blockGraph_endpoint (w : P.Vertex→ℝ) (hw : ∀ i,0≤ w i) (M : ℝ)
    (hA : EndpointBound (fun i=> w (P.oldV i)) P.A M)
    (hB : EndpointBound (fun i=> w (P.newV i)) P.B M) : EndpointBound w P.blockGraph M := by
  classical
  refine ⟨hA.1,?_,?_⟩
  · intro i
    rcases i with i|i
    · simpa [blockGraph,oldRow,oldV,Fintype.sum_sum_type] using hA.2.1 i
    · rcases i with a|i
      · simpa [blockGraph] using hA.1
      · rcases i with i|i
        · simpa [blockGraph,newRow,newV,Fintype.sum_sum_type] using hB.2.1 i
        · simpa [blockGraph] using hA.1
  · intro j
    rcases j with j|j
    · simpa [blockGraph,oldRow,newRow,oldV,Fintype.sum_sum_type] using hA.2.2 j
    · rcases j with a|j
      · simpa [blockGraph,oldRow,newRow,Fintype.sum_sum_type] using! mul_nonneg hA.1 (hw (P.intV a))
      · rcases j with j|j
        · simpa [blockGraph,oldRow,newRow,newV,Fintype.sum_sum_type] using hB.2.2 j
        · simpa [blockGraph,oldRow,newRow,Fintype.sum_sum_type] using! mul_nonneg hA.1 (hw (P.padV j))

theorem base_endpoint (N : ℕ) (hN : 0< N) (w : Fin (P.dimension N)→ℝ) (hw : ∀ i,0≤ w i) (M : ℝ)
    (hA : EndpointBound (fun i=> w (P.layoutEmbedding N hN (P.oldV i))) P.A M)
    (hB : EndpointBound (fun i=> w (P.layoutEmbedding N hN (P.newV i))) P.B M) :
    EndpointBound w (P.baseMatrix N hN) M := by
  unfold baseMatrix
  apply paddedMatrix_endpoint _ w hw
  exact P.blockGraph_endpoint _ (fun i=> hw _) M hA hB

end SeparatorData
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: SeparatorAssembly.lean -/

/-! Uniform Reach on the actual padded coordinate matrix, before the final
small first-subdiagonal perturbation. The end-block observation constants
and Q are fixed independently of R; the graph is then rescaled physically.
This is a finite theorem for all vectors and all prescribed powers, not a
compression-rank condition. Uncompiled proof-body source. -/
noncomputable section
open scoped Matrix BigOperators
namespace PositiveInvariantSubspace.LJW
namespace SeparatorData
variable {d b K : ℕ} (P : SeparatorData d b K)

/-- All geometric fields are retained; only the two end blocks are scaled.
The chain scalar Q is chosen independently of R. -/
def scaled (Q R : ℝ) : SeparatorData d b K where
  A := (R:ℂ) • P.A
  B := (R:ℂ) • P.B
  hd := P.hd
  hb := P.hb
  nilA := by rw [matrix_smul_power,P.nilA,smul_zero]
  nilB := by rw [matrix_smul_power,P.nilB,smul_zero]
  len := P.len
  len_ge := P.len_ge
  H := P.H
  len_le := P.len_le
  Q := Q
  pad := P.pad

@[simp] theorem scaled_position (Q R : ℝ) (N : ℕ) (i : P.Vertex) :
    (P.scaled Q R).position N i=P.position N i := by
  rcases i with i|i
  · rfl
  · rcases i with a|i
    · rfl
    · rcases i with i|i <;> rfl

@[simp] theorem scaled_layoutEmbedding (Q R : ℝ) (N : ℕ) (hN : 0< N) (i : P.Vertex) :
    (P.scaled Q R).layoutEmbedding N hN i=P.layoutEmbedding N hN i := by
  apply Fin.ext
  exact P.scaled_position Q R N i

theorem scaled_leftCoeffs (Q R : ℝ) (v : P.Vertex→ℂ) (n : Fin d) :
    (P.scaled Q R).leftCoeffs v n=(R:ℂ)^n.val*P.leftCoeffs v n := by
  change ((((R:ℂ) • P.A)^n.val) *ᵥ (fun i=> v (P.oldV i))) P.lastOld = _
  rw [matrix_smul_power,Matrix.smul_mulVec]
  rfl

theorem scaled_rightCoeffs (Q R : ℝ) (y : P.Vertex→ℂ) (n : Fin b) :
    (P.scaled Q R).rightCoeffs y n=(R:ℂ)^n.val*P.rightCoeffs y n := by
  change (∑ i : Fin b,y (P.newV i)*(((R:ℂ) • P.B)^n.val) i P.firstNew)=_
  rw [matrix_smul_power]
  change (∑ i : Fin b,y (P.newV i)*((R:ℂ)^n.val*(P.B^n.val) i P.firstNew))=
    (R:ℂ)^n.val*∑ i : Fin b,y (P.newV i)*(P.B^n.val) i P.firstNew
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem scaled_graded (Q R : ℝ) (N : ℕ) (hA : GradedWidth P.A N 1)
    (hB : GradedWidth P.B N 1) :
    GradedWidth (P.scaled Q R).A N 1 ∧ GradedWidth (P.scaled Q R).B N 1 := by
  constructor
  · intro i j hij
    apply hA i j
    intro hz
    apply hij
    simp [scaled,Matrix.smul_apply,hz]
  · intro i j hij
    apply hB i j
    intro hz
    apply hij
    simp [scaled,Matrix.smul_apply,hz]

theorem layout_contains_windows (N : ℕ) (hN : 0< N) (hK : 0< K)
    (i : Fin K) (a : Fin (d+b)) : P.len i+a.val< P.dimension N := by
  have hstr := P.stride_gt N hN i
  have hs := Nat.mul_le_mul_left (P.stride N) (show 1≤ K by omega)
  simp only [Nat.mul_one] at hs
  have ha := a.isLt
  unfold dimension offset afterChains
  omega

/-- The actual scaled graph followed by its physical scalar rescaling.
The dimension, positions and graph lengths do not depend on Q or R. -/
def physicalMatrixAt (N : ℕ) (hN : 0< N) (Q R : ℝ) : SquareMatrix (P.dimension N) :=
  ((R⁻¹:ℝ):ℂ) • (P.scaled Q R).coordinateMatrix N hN

/-- The two constructions are definitionally the same matrix: selecting Q
first and then scaling the ends leaves the geometry unchanged. -/
theorem physicalMatrixAt_eq (N : ℕ) (hN : 0< N) (Q R : ℝ) :
    P.physicalMatrixAt N hN Q R=(P.withQ Q).physicalMatrix N hN R := by
  rfl

/-- Construct Q and a uniform positive margin from the unscaled matrices.
For all R, all requested k and all full-space input/output vectors satisfying
the endpoint tests, an actual sampled power has this positive observation.
The hypotheses on v,y are precisely the quantitative finite test bounds;
no transfer, polynomial, reach, or noncancellation hypothesis is made.

The output y is the *conjugated weighted output* as in the raw L1 pairing.
To use this as a norm-one Reach witness the physical matrix still has to be
made contractive and perturbed to restore its strict first subdiagonal. -/
theorem uniform_physical_reach (N C Lmin : ℕ) (hN : 0< N) (hK : 0< K)
    (hD : d+b≤ K*C) (hlen : P.len=fun i=> gradedLength N K C i.val)
    (hlo : ∀ i : Fin K,Lmin≤ P.len i) (hdL : d≤ Lmin) (hbL : b≤ Lmin)
    (hLast : Nat.ModEq N P.lastOld.val 0)
    (hA : LowerWidth P.A 1) (hB : LowerWidth P.B 1)
    (hsubA : ∀ i j : Fin d,i.val=j.val+1 → P.A i j≠0)
    (hsubB : ∀ i j : Fin b,i.val=j.val+1 → P.B i j≠0)
    (gA : GradedWidth P.A N 1) (gB : GradedWidth P.B N 1)
    (u0 y0 V W : ℝ) (hu0 : 0< u0) (hy0 : 0< y0) (hV : 0≤ V) (hW : 0≤ W) :
    ∃ Q : ℝ,1≤ Q ∧ ∃ m : ℝ,0< m ∧
    ∀ R : ℝ,1≤ R → ∀ k r : ℕ,0< k → k∣K →
    ∀ v y : Fin (P.dimension N)→ℂ,
      let a := fun i=> v (P.layoutEmbedding N hN i)
      let c := fun i=> y (P.layoutEmbedding N hN i)
      u0≤ coeffL1 (fun i : Fin d=> a (P.oldV i)) →
      y0≤ coeffL1 (fun i : Fin b=> c (P.newV i)) →
      (∀ i : Fin d,a (P.oldV i)≠0 → Nat.ModEq (Nat.gcd N k) i.val r) →
      (∀ i : Fin b,c (P.newV i)≠0 → Nat.ModEq (Nat.gcd N k) i.val r) →
      (∀ i : Internal P.len,‖a (P.intV i)‖≤ V) →
      (∀ i : Internal P.len,‖c (P.intV i)‖≤ W) →
      ∃ n : Fin (P.dimension N),k∣n.val ∧ Lmin≤ n.val ∧
        m/R^(P.dimension N-1)≤‖∑ i,y i*((P.physicalMatrixAt N hN Q R)^n.val *ᵥ v) i‖ := by
  obtain ⟨cF,hcF,hF⟩ := lastObservation_uniform P.A P.hd hA hsubA
  obtain ⟨cH,hcH,hH⟩ := firstObservation_uniform P.B P.hb hB hsubB
  obtain ⟨c,hc,hconv⟩ := arrayConvolution_uniform_lower d b
  let cf := cF*u0
  let ch := cH*y0
  let Q := reachQ c cf ch (Fintype.card (Internal P.len):ℝ) V W
  have hcf : 0< cf := mul_pos hcF hu0
  have hch : 0< ch := mul_pos hcH hy0
  have hQ : 1≤ Q := reachQ_ge_one c cf ch _ V W
  let D := P.dimension N
  have hDp : 0< D := by dsimp [D,dimension]; have := P.hb; omega
  have hDr : 0<(D:ℝ) := by exact_mod_cast hDp
  have hQp : 0< Q := lt_of_lt_of_le zero_lt_one hQ
  let m := Q^P.H*c*cf*ch/2
  have hm : 0< m := by dsimp [m]; positivity
  refine ⟨Q,hQ,m/(D:ℝ),div_pos hm hDr,?_⟩
  intro R hR k r hk hkK v y
  dsimp only
  intro hu hy hvGrade hyGrade hvBound hyBound
  let a : P.Vertex→ℂ := fun i=> v (P.layoutEmbedding N hN i)
  let z : P.Vertex→ℂ := fun i=> y (P.layoutEmbedding N hN i)
  let S := P.scaled Q R
  have hfl : cf≤ coeffL1 (S.leftCoeffs a) := by
    calc
      cf≤ cF*coeffL1 (fun i : Fin d=> a (P.oldV i)) := mul_le_mul_of_nonneg_left hu hcF.le
      _≤ coeffL1 (fun n : Fin d=>(R:ℂ)^n.val*P.leftCoeffs a n) := hF _ R hR
      _=coeffL1 (S.leftCoeffs a) := (congrArg coeffL1 (funext (P.scaled_leftCoeffs Q R a))).symm
  have hgl : ch≤ coeffL1 (S.rightCoeffs z) := by
    calc
      ch≤ cH*coeffL1 (fun i : Fin b=> z (P.newV i)) := mul_le_mul_of_nonneg_left hy hcH.le
      _≤ coeffL1 (fun n : Fin b=>(R:ℂ)^n.val*P.rightCoeffs z n) := hH _ R hR
      _=coeffL1 (S.rightCoeffs z) := (congrArg coeffL1 (funext (P.scaled_rightCoeffs Q R z))).symm
  obtain ⟨gSA,gSB⟩ := P.scaled_graded Q R N gA gB
  have hgconv := hconv (S.leftCoeffs a) (S.rightCoeffs z)
  have hsect := S.convolution_sector N k r gSA gSB hLast a z hvGrade hyGrade
  have hwin := S.actual_window_bounds N C k Lmin D hN hK hk hkK hD hlen hlo
    (P.layout_contains_windows N hN hK) hdL hbL c cf ch V W hc hcf hch hV hW
    (by rfl) a z hsect hfl hgl hgconv hvBound hyBound
  have hmass : m≤ coeffL1 (sampledCoeff k Lmin (S.powerCoeffs a z D)) := by
    have hfg : c*cf*ch≤ c*coeffL1 (S.leftCoeffs a)*coeffL1 (S.rightCoeffs z) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hfl hc.le) hgl hch.le (mul_nonneg hc.le (coeffL1_nonneg _))
    calc
      m≤ Q^P.H*coeffL1 (arrayConvolution (S.leftCoeffs a) (S.rightCoeffs z))/2 := by
        dsimp [m]
        have he := mul_le_mul_of_nonneg_left (hfg.trans hgconv) (pow_nonneg hQp.le P.H)
        linarith only [he,show Q^P.H*(c*cf*ch)=Q^P.H*c*cf*ch by ring]
      _≤_ := hwin.1
  obtain ⟨n,hnk,hnL,hnm⟩ := retained_large hDp k Lmin (S.powerCoeffs a z D) m hm hmass
  have hn : 0< n.val := by have := P.hd; omega
  have hz : m/(D:ℝ)≤‖∑ i,y i*((S.coordinateMatrix N hN)^n.val *ᵥ v) i‖ := by
    erw [S.coordinate_observe N hN v y n.val hn]
    have eqE : S.layoutEmbedding N hN = P.layoutEmbedding N hN := by
      ext j
      exact congrArg Fin.val (P.scaled_layoutEmbedding Q R N hN j)
    rw [eqE]
    exact hnm
  refine ⟨n,hnk,hnL,?_⟩
  exact physical_observation (S.coordinateMatrix N hN) v y R hR D n (m/(D:ℝ))
    (div_nonneg hm.le hDr.le) hz

end SeparatorData
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: SeparatorFiniteStep.lean -/

/-! The completed finite POWER Reach assembly (new, uncompiled proof bodies).
Geometry is selected before the physical weights and tolerances. The two
end blocks are arbitrary admissible positive blocks; there is no assumed
Reach or Split. The companion selector/finite jet Split is a separate step.
In particular, the matrix returned here dominates the zero-chain block,
has positive first subdiagonal, and all sector tests have a common margin. -/
noncomputable section
open scoped Matrix BigOperators ComplexOrder
namespace PositiveInvariantSubspace.LJW

/-- A conservative schedule; all parameters are natural and independent of
any perturbation or test. -/
def separatorC (d b K : ℕ) : ℕ := d+b+2*K+2

theorem separatorC_le_length (d b N K : ℕ) (hN : 0< N) (hK : 0< K) (i : ℕ) :
    separatorC d b K≤ gradedLength N K (separatorC d b K) i := by
  have h1 : separatorC d b K≤ K*separatorC d b K := by
    simpa using Nat.mul_le_mul_right (separatorC d b K) (show 1≤ K by omega)
  have h2 : K*separatorC d b K≤ K*separatorC d b K*(i+1) := by
    simpa using Nat.mul_le_mul_left (K*separatorC d b K) (show 1≤ i+1 by omega)
  have h3 : separatedLength K (separatorC d b K) i≤ N*separatedLength K (separatorC d b K) i := by
    simpa using Nat.mul_le_mul_right (separatedLength K (separatorC d b K) i) (show 1≤ N by omega)
  unfold gradedLength
  exact h1.trans (h2.trans ((Nat.le_add_right _ _).trans h3))

/-- The geometric choice is explicit, and does not depend on either the
norms or actual entries of the two end blocks. -/
def canonicalSeparator {d b : ℕ} (N K : ℕ) (hN : 0< N) (hK : 0< K)
    (A : SquareMatrix d) (B : SquareMatrix b) (hd : 0< d) (hb : 0< b)
    (hA : LowerWidth A 1) (hB : LowerWidth B 1) : SeparatorData d b K where
  A := A
  B := B
  hd := hd
  hb := hb
  nilA := rawLower_nilpotent A hA
  nilB := rawLower_nilpotent B hB
  len := fun i=> gradedLength N K (separatorC d b K) i.val
  len_ge := fun i=>(show 2≤ separatorC d b K by unfold separatorC; omega).trans
    (separatorC_le_length d b N K hN hK i.val)
  H := gradedLength N K (separatorC d b K) K
  len_le := by
    intro i
    have h := Nat.mul_le_mul_left (K*separatorC d b K) (show i.val+1≤ K+1 by have := i.isLt; omega)
    have hh : separatedLength K (separatorC d b K) i.val≤
        separatedLength K (separatorC d b K) K := by
      unfold separatedLength
      exact Nat.add_le_add h i.isLt.le
    exact Nat.mul_le_mul_left N hh
  Q := 1
  pad := 0

section Pair
variable {ι : Type*} [Fintype ι]

def weightedOutput (w : ι→ℝ) (u : ι→ℂ) : ι→ℂ := fun i=>(w i:ℂ)*star (u i)

theorem weightedOutput_coeffL1 (w : ι→ℝ) (u : ι→ℂ) (hw : ∀ i,0≤ w i) :
    coeffL1 (weightedOutput w u)=rawL1 w u := by
  unfold coeffL1 rawL1 weightedOutput
  apply Finset.sum_congr rfl
  intro i _
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hw i),norm_star]

theorem weightedOutput_support (w : ι→ℝ) (u : ι→ℂ) (i : ι)
    (h : weightedOutput w u i≠0) : u i≠0 := by
  intro he
  exact h (by simp [weightedOutput,he])

theorem rawPair_weightedOutput (w : ι→ℝ) (v u : ι→ℂ) :
    rawPair w v u=∑ i,weightedOutput w u i*v i := by
  unfold rawPair weightedOutput
  apply Finset.sum_congr rfl
  intro i _; ring

theorem rawPair_smul_left (w : ι→ℝ) (z : ℂ) (v u : ι→ℂ) :
    rawPair w (z • v) u=z*rawPair w v u := by
  unfold rawPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem weightedOutput_point (w : ι→ℝ) (u : ι→ℂ) (hw : ∀ i,0≤ w i) (i : ι) :
    ‖weightedOutput w u i‖≤ rawL1 w u := by
  rw [←weightedOutput_coeffL1 w u hw]
  exact Finset.single_le_sum (fun j _=> norm_nonneg (weightedOutput w u j)) (Finset.mem_univ i)

end Pair

namespace SeparatorData
variable {d b K : ℕ} (P : SeparatorData d b K)

/-- The actual finite-sector test. Nonzero coordinates are in the same
sector in the WHOLE coordinate space (not only in the two end blocks).
Both norms are weighted L¹. The two end mass conditions use their actual
physical cell weights. -/
def PowerTest (N : ℕ) (hN : 0< N) (w : Fin (P.dimension N)→ℝ)
    (a c V W : ℝ) (k : ℕ) (v u : Fin (P.dimension N)→ℂ) : Prop :=
  0< k ∧ k∣K ∧ rawL1 w v≤ V ∧ rawL1 w u≤ W ∧
  a≤ rawL1 (fun i=> w (P.layoutEmbedding N hN (P.oldV i)))
    (fun i=> v (P.layoutEmbedding N hN (P.oldV i))) ∧
  c≤ rawL1 (fun i=> w (P.layoutEmbedding N hN (P.newV i)))
    (fun i=> u (P.layoutEmbedding N hN (P.newV i))) ∧
  ∃ r : ℕ, (∀ i,v i≠0→Nat.ModEq (Nat.gcd N k) i.val r) ∧
    (∀ i,u i≠0→Nat.ModEq (Nat.gcd N k) i.val r)

/-- A phase multiple of a retained power is already a member of the
norm-one ideal. No assumption on the sign of v or u. -/
theorem retained_phase_witness {D : ℕ} (w : Fin D→ℝ) (hw : ∀ i,0≤ w i)
    (S : SquareMatrix D) (hS : EndpointBound w S 1) (v u : Fin D→ℂ)
    (n : ℕ) (μ : ℝ) (h : μ≤‖rawPair w (S^n *ᵥ v) u‖) :
    ∃ z : ℂ, ‖z‖≤1 ∧ EndpointBound w (z • S^n) 1 ∧
      μ≤(rawPair w ((z • S^n) *ᵥ v) u).re := by
  let s := rawPair w (S^n *ᵥ v) u
  let z := matchingPhase s
  have hz : ‖z‖≤1 := matchingPhase_norm s
  refine ⟨z,hz,?_,?_⟩
  · have he := endpoint_pow w hw S 1 hS n
    have he' : EndpointBound w (S^n) 1 := by simpa using he
    exact endpoint_mono hw (endpoint_smul w (S^n) z 1 he') (by simpa using hz)
  · rw [Matrix.smul_mulVec,rawPair_smul_left,matchingPhase_mul,Complex.ofReal_re]
    exact h

/-- Fixed positive cell weights turn the old-end weighted mass into a
strictly positive unweighted coefficient mass. The finite total weight,
not 1, is used as an upper bound. -/
theorem left_coeff_lower (N : ℕ) (hN : 0< N) (w : Fin (P.dimension N)→ℝ)
    (ω : ℝ) (hω : 0<ω) (hw : ∀ i,ω≤ w i)
    (v : Fin (P.dimension N)→ℂ) (a : ℝ)
    (ha : a≤ rawL1 (fun i=> w (P.layoutEmbedding N hN (P.oldV i)))
      (fun i=> v (P.layoutEmbedding N hN (P.oldV i)))) :
    a/(1+∑ j,w j)≤ coeffL1 (fun i : Fin d=> v (P.layoutEmbedding N hN (P.oldV i))) := by
  have hw0 : ∀ i,0≤ w i := fun i=> hω.le.trans (hw i)
  have hs : 0≤∑ j,w j := Finset.sum_nonneg (fun j _=> hw0 j)
  rw [div_le_iff₀ (by linarith : 0<1+∑ j,w j)]
  calc
    a≤_ := ha
    _≤∑ i : Fin d,(1+∑ j,w j)*‖v (P.layoutEmbedding N hN (P.oldV i))‖ := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (Finset.single_le_sum (fun j _=> hw0 j)
        (Finset.mem_univ (P.layoutEmbedding N hN (P.oldV i)))).trans (by linarith)
    _=_ := by rw [← Finset.mul_sum, coeffL1, mul_comm]

/-- Complete finite power Reach for a fixed separator geometry, with the
actual weighted norm, arbitrary full-space tests, and a positive common
margin. Tolerance is chosen AFTER the weights, and the scalar Q is chosen
BEFORE the physical scale R. The only input blocks are ordinary admissible
matrices. The resulting S dominates the unperturbed zero-chain block. -/
theorem finite_power_reach (N C Lmin : ℕ) (hN : 0< N) (hK : 0< K)
    (hD : d+b≤ K*C) (hlen : P.len=fun i=> gradedLength N K C i.val)
    (hlo : ∀ i : Fin K,Lmin≤ P.len i) (hdL : d≤ Lmin) (hbL : b≤ Lmin)
    (h2K : 2*K≤ Lmin) (hd : N∣d-1) (hp : N∣P.pad)
    (hA : LowerWidth P.A 1) (hB : LowerWidth P.B 1)
    (gA : GradedWidth P.A N 1) (gB : GradedWidth P.B N 1)
    (posA : ∀ i j,0≤ P.A i j) (posB : ∀ i j,0≤ P.B i j)
    (subA : ∀ i j : Fin d,i.val=j.val+1→0< P.A i j)
    (subB : ∀ i j : Fin b,i.val=j.val+1→0< P.B i j)
    (w : Fin (P.dimension N)→ℝ) (ω M δ a c V W : ℝ)
    (hω : 0<ω) (hw : ∀ i,ω≤ w i) (hM : M<1) (hδ : 0<δ)
    (ha : 0< a) (hc : 0< c) (hV : 0≤ V) (hW : 0≤ W)
    (endA : EndpointBound (fun i=> w (P.layoutEmbedding N hN (P.oldV i))) P.A M)
    (endB : EndpointBound (fun i=> w (P.layoutEmbedding N hN (P.newV i))) P.B M) :
    ∃ (S : SquareMatrix (P.dimension N)) (M' μ : ℝ), M'<1 ∧ 0<μ ∧
      EndpointBound w S M' ∧ EndpointBound w (S-P.baseMatrix N hN) δ ∧
      (∀ i j,P.baseMatrix N hN i j≤ S i j) ∧ (∀ i j,0≤ S i j) ∧
      LowerWidth S 1 ∧ GradedWidth S N 1 ∧
      (∀ i j : Fin (P.dimension N),i.val=j.val+1→0< S i j) ∧ S^(P.dimension N)=0 ∧
      ∀ k v u,P.PowerTest N hN w a c V W k v u →
        ∃ (n : Fin (P.dimension N)) (z : ℂ), k∣n.val ∧ 2*k≤ n.val ∧
          ‖z‖≤1 ∧ EndpointBound w (z • S^n.val) 1 ∧
          μ≤(rawPair w ((z • S^n.val) *ᵥ v) u).re := by
  have hwn : ∀ i,0≤ w i := fun i=> hω.le.trans (hw i)
  let total := 1+∑ j,w j
  have ht : 0< total := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => hwn i)
  have hlast : Nat.ModEq N P.lastOld.val 0 := hd.modEq_zero_nat
  obtain ⟨Q,hQ,m,hm,hReach⟩ := P.uniform_physical_reach N C Lmin hN hK hD hlen hlo hdL hbL
    hlast hA hB (fun i j h=>(subA i j h).ne') (fun i j h=>(subB i j h).ne') gA gB
    (a/total) c (V/ω) W (div_pos ha ht) hc (div_nonneg hV hω.le) hW
  let G := P.withQ Q
  let e := min (δ/2) ((1-M)/4)
  have he : 0< e := lt_min (by linarith) (by linarith)
  have heδ : e≤δ/2 := min_le_left _ _
  have heM : e≤(1-M)/4 := min_le_right _ _
  let B := G.chainBudget N w ω
  have hB0 : 0≤ B := G.chainBudget_nonneg N w ω hQ
  let R := max 1 ((B+1)/e)
  have hR : 1≤ R := le_max_left _ _
  have hRp : 0< R := zero_lt_one.trans_le hR
  have hRe : B/R≤ e := by
    rw [div_le_iff₀ hRp]
    have hh := (div_le_iff₀ he).mp (le_max_right (1:ℝ) ((B+1)/e))
    linarith
  have hbaseG : G.baseMatrix N hN = P.baseMatrix N hN := by
    let e : P.Vertex ↪ Fin (P.dimension N) := G.layoutEmbedding N hN
    have heq : e = P.layoutEmbedding N hN := by
      ext i
      rcases i with i | a | i | i <;> rfl
    have hblock : G.blockGraph = P.blockGraph := by
      ext i j
      rcases i with i | a | i | i <;> rcases j with j | c | j | j <;> rfl
    change paddedMatrix e (G.blockGraph : Matrix P.Vertex P.Vertex ℂ) = _
    rw [heq, hblock]
    rfl
  let A : SquareMatrix (P.dimension N) := G.physicalMatrix N hN R
  have hclose : EndpointBound w (A-P.baseMatrix N hN) e := by
    have h := G.physical_close N hN w ω hω hw hQ R hRp
    erw [← hbaseG]
    exact endpoint_mono hwn h hRe
  have hbase := P.base_endpoint N hN w hwn M endA endB
  have hbound : EndpointBound w A (M+e) := by
    have h := endpoint_add w hwn (P.baseMatrix N hN) (A-P.baseMatrix N hN) M e hbase hclose
    rw [show P.baseMatrix N hN+(A-P.baseMatrix N hN)=A by abel] at h
    exact h
  have hme : M+e<1 := by linarith
  have hpos := G.physical_positive N hN R hRp (zero_le_one.trans hQ) posA posB
  have hdom : ∀ i j,P.baseMatrix N hN i j≤ A i j := by
    intro i j
    erw [← hbaseG]
    change G.baseMatrix N hN i j≤ G.physicalMatrix N hN R i j
    rw [G.physical_decompose N hN R hRp]
    have hr : (0:ℂ)≤((R⁻¹:ℝ):ℂ) := by exact_mod_cast inv_nonneg.mpr hRp.le
    exact le_add_of_nonneg_right (mul_nonneg hr (paddedMatrix_positive _ _
      (G.chainGraph_positive (zero_le_one.trans hQ)) i j))
  have hlength : ∀ i,N∣G.len i := by intro i; rw [show G.len=P.len by rfl,hlen]; exact gradedLength_dvd _ _ _ _
  obtain ⟨hl,hg⟩ := G.physical_lower_graded N hN hd hp hlength hA hB gA gB R
  let m0 := m/R^(P.dimension N-1)
  have hm0 : 0< m0 := div_pos hm (pow_pos hRp _)
  have htest : ∀ k v u,P.PowerTest N hN w a c V W k v u →
      rawL1 w v≤ V ∧ rawL1 w u≤ W ∧ ∃ n : Fin (P.dimension N),k∣n.val ∧
        Lmin≤ n.val ∧ m0≤‖rawPair w (A^n.val *ᵥ v) u‖ := by
    intro k v u htst
    obtain ⟨hk,hkK,hv,hu,hvl,hur,r,hvg,hug⟩ := htst
    let y := weightedOutput w u
    have hleft : a/total≤ coeffL1 (fun i : Fin d=> v (P.layoutEmbedding N hN (P.oldV i))) :=
      P.left_coeff_lower N hN w ω hω hw v a hvl
    have hright : c≤ coeffL1 (fun i : Fin b=> y (P.layoutEmbedding N hN (P.newV i))) := by
      change c≤ coeffL1 (weightedOutput (fun i=> w (P.layoutEmbedding N hN (P.newV i)))
        (fun i=> u (P.layoutEmbedding N hN (P.newV i))))
      rw [weightedOutput_coeffL1 _ _ (fun i=> hwn _)]
      exact hur
    have hgradeL (i : Fin d) (hi : v (P.layoutEmbedding N hN (P.oldV i))≠0) :
        Nat.ModEq (Nat.gcd N k) i.val r := hvg _ hi
    have hgradeR (i : Fin b) (hi : y (P.layoutEmbedding N hN (P.newV i))≠0) :
        Nat.ModEq (Nat.gcd N k) i.val r := by
      have hg0 := (P.offset_dvd N hN hd hp).modEq_zero_nat.of_dvd (Nat.gcd_dvd_left N k)
      have hh := hug _ (weightedOutput_support w u _ hi)
      change Nat.ModEq (Nat.gcd N k) (P.offset N+i.val) r at hh
      exact (by simpa using (hg0.add_right i.val).symm.trans hh)
    have hvi (i : Internal P.len) : ‖v (P.layoutEmbedding N hN (P.intV i))‖≤ V/ω :=
      (rawL1_entry_bound w ω hω hw v _).trans (div_le_div_of_nonneg_right hv hω.le)
    have hyi (i : Internal P.len) : ‖y (P.layoutEmbedding N hN (P.intV i))‖≤ W :=
      (weightedOutput_point w u hwn _).trans hu
    obtain ⟨n,hnk,hnL,hnm⟩ := hReach R hR k r hk hkK v y hleft hright hgradeL hgradeR hvi hyi
    refine ⟨hv,hu,n,hnk,hnL,?_⟩
    rw [P.physicalMatrixAt_eq] at hnm
    rw [rawPair_weightedOutput]
    exact hnm
  obtain ⟨S,M',hM',hS,hSA,hAS,hposS,hLS,hGS,hsubS,hnilS,hFinal⟩ :=
    restore_uniform_reach A w ω (M+e) (δ/2) m0 V W hω hw hme (by linarith)
      hm0 hV hW hbound hpos hl hg (P.PowerTest N hN w a c V W) Lmin htest
  have hsum : EndpointBound w (S-P.baseMatrix N hN) δ := by
    have h := endpoint_add w hwn (S-A) (A-P.baseMatrix N hN) (δ/2) e hSA hclose
    rw [show (S-A)+(A-P.baseMatrix N hN)=S-P.baseMatrix N hN by abel] at h
    exact endpoint_mono hwn h (by linarith)
  refine ⟨S,M',m0/2,hM',by positivity,hS,hsum,fun i j=>(hdom i j).trans (hAS i j),
    hposS,hLS,hGS,hsubS,hnilS,?_⟩
  intro k v u htst
  obtain ⟨n,hnk,hnL,hnm⟩ := hFinal k v u htst
  obtain ⟨z,hz,hzb,hzp⟩ := retained_phase_witness w hwn S (endpoint_mono hwn hS hM'.le) v u n.val (m0/2) hnm
  have hkK : k≤ K := Nat.le_of_dvd hK htst.2.1
  exact ⟨n,z,hnk,(Nat.mul_le_mul_left 2 hkK).trans (h2K.trans hnL),hz,hzb,hzp⟩

end SeparatorData
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: CompanionCoordinates.lean -/

/-! Coordinate-first reindexing and exact polynomial identities for the
positive companion. This removes the dependency on a Hilbert-space norm
or on an unspecified choice of a coordinate equivalence. New, uncompiled. -/
noncomputable section
open Polynomial
open scoped Matrix BigOperators ComplexOrder
namespace PositiveInvariantSubspace.LJW

section Corners
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

theorem paddedMatrix_zero (e : ι↪κ) : paddedMatrix e (0 : Matrix ι ι ℂ)=0 := by
  ext i j
  by_contra h
  obtain ⟨a,b,_,_,hz⟩ := paddedMatrix_support e (0 : Matrix ι ι ℂ) i j (by simpa using h)
  exact hz rfl

theorem paddedMatrix_mul (e : ι↪κ) (A B : Matrix ι ι ℂ) :
    paddedMatrix e (A*B)=paddedMatrix e A*paddedMatrix e B := by
  unfold paddedMatrix
  rw [zeroBlock_mul,transported_mul]

theorem paddedMatrix_neg (e : ι↪κ) (A : Matrix ι ι ℂ) :
    paddedMatrix e (-A)= -paddedMatrix e A := by
  simpa using paddedMatrix_smul e (-1:ℂ) A

theorem paddedMatrix_sub (e : ι↪κ) (A B : Matrix ι ι ℂ) :
    paddedMatrix e (A-B)=paddedMatrix e A-paddedMatrix e B := by
  simp only [sub_eq_add_neg,paddedMatrix_add,paddedMatrix_neg]

theorem paddedMatrix_sum {α : Type*} (s : Finset α) (e : ι↪κ) (A : α→Matrix ι ι ℂ) :
    paddedMatrix e (∑ j ∈ s,A j)=∑ j ∈ s,paddedMatrix e (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [paddedMatrix_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha,paddedMatrix_add,ih,Finset.sum_insert ha]

theorem paddedMatrix_comp (e : ι↪κ) (f : κ↪τ) (A : Matrix ι ι ℂ) :
    paddedMatrix f (paddedMatrix e A)=paddedMatrix (e.trans f) A := by
  ext i j
  by_cases h : paddedMatrix f (paddedMatrix e A) i j=0
  · rw [h]
    by_contra hn
    obtain ⟨a,b,rfl,rfl,_⟩ := paddedMatrix_support (e.trans f) A i j (Ne.symm hn)
    change paddedMatrix f (paddedMatrix e A) (f (e a)) (f (e b))=0 at h
    rw [paddedMatrix_apply,paddedMatrix_apply] at h
    exact hn (h.symm.trans (paddedMatrix_apply (e.trans f) A a b).symm)
  · obtain ⟨a,b,rfl,rfl,hab⟩ := paddedMatrix_support f (paddedMatrix e A) i j h
    obtain ⟨c,d,rfl,rfl,_⟩ := paddedMatrix_support e A a b hab
    rw [paddedMatrix_apply,paddedMatrix_apply]
    exact (paddedMatrix_apply (e.trans f) A c d).symm

/-- Products of distinct corners vanish exactly, even with arbitrary
padding weights. -/
theorem paddedMatrix_disjoint_mul (e : ι↪τ) (f : κ↪τ)
    (h : ∀ i j,e i≠f j) (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    paddedMatrix e A*paddedMatrix f B=0 := by
  ext i j
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  by_cases ha : paddedMatrix e A i l=0
  · simp [ha]
  · by_cases hb : paddedMatrix f B l j=0
    · simp [hb]
    · obtain ⟨a,c,_,hc,_⟩ := paddedMatrix_support e A i l ha
      obtain ⟨b,d,hb',_,_⟩ := paddedMatrix_support f B l j hb
      exact False.elim (h c b (hc.symm.trans hb'))

theorem matrix_aeval_support (A : Matrix ι ι ℂ) (p : ℂ[X]) :
    aeval A p=∑ j ∈ p.support,p.coeff j • A^j := by
  calc
    _=aeval A (∑ j ∈ p.support,C (p.coeff j)*X^j) := congrArg (aeval A) p.as_sum_support_C_mul_X_pow
    _=_ := by simp [Algebra.algebraMap_eq_smul_one]

theorem transported_smul (e : ι≃κ) (z : ℂ) (A : Matrix ι ι ℂ) :
    transported e (z • A)=z • transported e A := rfl

theorem transported_sum {α : Type*} (s : Finset α) (e : ι≃κ) (A : α→Matrix ι ι ℂ) :
    transported e (∑ i ∈ s,A i)=∑ i ∈ s,transported e (A i) := by
  ext i j
  simp [transported,Matrix.sum_apply]

theorem transported_aeval (e : ι≃κ) (A : Matrix ι ι ℂ) (p : ℂ[X]) :
    transported e (aeval A p)=aeval (transported e A) p := by
  simp only [matrix_aeval_support,transported_sum,transported_smul,transported_pow]

theorem transported_endpoint (e : ι≃κ) (w : κ→ℝ) (A : Matrix ι ι ℂ) (M : ℝ)
    (hA : EndpointBound (fun i=> w (e i)) A M) : EndpointBound w (transported e A) M := by
  refine ⟨hA.1,?_,?_⟩
  · intro i
    obtain ⟨i,rfl⟩ := e.surjective i
    rw [←e.sum_comp (fun j=>‖transported e A (e i) j‖)]
    simpa only [transported_apply] using hA.2.1 i
  · intro j
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [←e.sum_comp (fun i=> w i*‖transported e A i (e j)‖)]
    simpa only [transported_apply] using hA.2.2 j

/-- Evaluation commutes with the nonunital corner for a polynomial with
zero constant coefficient. This explicitly excludes the false identity
for the constant polynomial. -/
theorem paddedMatrix_aeval (e : ι↪κ) (A : Matrix ι ι ℂ) (p : ℂ[X]) (hp : p.coeff 0=0) :
    paddedMatrix e (aeval A p)=aeval (paddedMatrix e A) p := by
  rw [matrix_aeval_support,matrix_aeval_support,paddedMatrix_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj0 : 0< j := by
    have hn : p.coeff j≠0 := mem_support_iff.mp hj
    by_contra! h
    have : j=0 := by omega
    exact hn (by simpa [this] using hp)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
  rw [paddedMatrix_smul,←paddedMatrix_pow_succ]

/-- Positive powers of the sum of two disjoint corners separate exactly. -/
theorem paddedPair_pow_succ (e : ι↪τ) (f : κ↪τ) (h : ∀ i j,e i≠f j)
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (n : ℕ) :
    (paddedMatrix e A+paddedMatrix f B)^(n+1)=paddedMatrix e (A^(n+1))+paddedMatrix f (B^(n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,add_mul,mul_add,mul_add,←paddedMatrix_mul,←paddedMatrix_mul]
    rw [paddedMatrix_disjoint_mul e f h, paddedMatrix_disjoint_mul f e (fun j i=>(h i j).symm)]
    simp only [add_zero,zero_add,←pow_succ]

theorem paddedPair_eval (e : ι↪τ) (f : κ↪τ) (h : ∀ i j,e i≠f j)
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (p : ℂ[X]) (hp : p.coeff 0=0) :
    aeval (paddedMatrix e A+paddedMatrix f B) p=
      paddedMatrix e (aeval A p)+paddedMatrix f (aeval B p) := by
  rw [matrix_aeval_support,matrix_aeval_support,matrix_aeval_support,paddedMatrix_sum,paddedMatrix_sum,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hj0 : 0< j := by
    have hn := mem_support_iff.mp hj
    by_contra! hz
    have h0 : j=0 := by omega
    exact hn (by rw [h0,hp])
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
  rw [paddedPair_pow_succ e f h,smul_add,paddedMatrix_smul,paddedMatrix_smul]

end Corners

section Companion
variable {m d N : ℕ}

/-- Exactly i*m+j, matching the already verified coordinate arithmetic
used in the old project. The codomain size is d*m. -/
def companionOrder (m d : ℕ) : (Fin m × Fin d)≃Fin (d*m) :=
  (Equiv.prodComm (Fin m) (Fin d)).trans finProdFinEquiv

@[simp] theorem companionOrder_val (a : Fin m×Fin d) :
    (companionOrder m d a).val=rawCompanionIndex a := by
  change a.1.val+m*a.2.val=a.2.val*m+a.1.val
  ac_rfl

def orderedCompanion (m : ℕ) (t : SquareMatrix d) (η : ℝ) : SquareMatrix (d*m) :=
  transported (companionOrder m d) (rawCompanion m t η)

def orderedDiagonal (m : ℕ) (t : SquareMatrix d) : SquareMatrix (d*m) :=
  transported (companionOrder m d) (rawDiagonal m t)

def zeroCopy (hm : 0< m) : Fin d↪Fin m×Fin d :=
  ⟨fun i=>(⟨0,hm⟩,i),fun _ _ h=> congrArg Prod.snd h⟩

@[simp] theorem zeroCopy_apply (hm : 0 < m) (i : Fin d) : zeroCopy hm i = (⟨0,hm⟩,i) := rfl

def firstCopy (hm : 0< m) : Fin d↪Fin (d*m) :=
  (zeroCopy hm).trans (companionOrder m d).toEmbedding

@[simp] theorem firstCopy_val (hm : 0< m) (i : Fin d) : (firstCopy hm i).val=i.val*m := by
  simp [firstCopy,rawCompanionIndex]

theorem orderedCompanion_admissible (hm : 2≤ m) (hmN : Nat.ModEq N m 1)
    (t : SquareMatrix d) (η : ℝ) (hη : 0<η) (ht : LowerWidth t 1)
    (hgrade : GradedWidth t N 1) (hpos : ∀ i j,0≤ t i j)
    (hsub : ∀ i j : Fin d,i.val=j.val+1→0< t i j) :
    (∀ i j,0≤ orderedCompanion m t η i j) ∧ LowerWidth (orderedCompanion m t η) 1 ∧
    GradedWidth (orderedCompanion m t η) N 1 ∧
    (∀ i j : Fin (d*m),i.val=j.val+1→0< orderedCompanion m t η i j) := by
  have hraw : ∀ i j : Fin d,i≤ j→t i j=0 := fun i j h=> ht i j (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    exact rawCompanion_positive t η hpos hη.le _ _
  · intro i j hij
    obtain ⟨a,rfl⟩ := (companionOrder m d).surjective i
    obtain ⟨b,rfl⟩ := (companionOrder m d).surjective j
    rw [orderedCompanion,transported_apply]
    simp only [companionOrder_val] at hij
    exact rawCompanion_lower hm t η hraw a b (by omega)
  · intro i j hij
    obtain ⟨a,rfl⟩ := (companionOrder m d).surjective i
    obtain ⟨b,rfl⟩ := (companionOrder m d).surjective j
    rw [orderedCompanion,transported_apply] at hij
    simpa only [companionOrder_val] using rawCompanion_graded hmN t hgrade η a b hij
  · intro i j hij
    obtain ⟨a,rfl⟩ := (companionOrder m d).surjective i
    obtain ⟨b,rfl⟩ := (companionOrder m d).surjective j
    rw [orderedCompanion,transported_apply]
    simp only [companionOrder_val] at hij
    exact rawCompanion_subdiagonal hm t η hη hsub a b hij

/-- The zero-coupling limit is exactly the prescribed plus copy. -/
theorem orderedCompanion_zero (hm : 0< m) (t : SquareMatrix d) :
    orderedCompanion m t 0=paddedMatrix (firstCopy hm) t := by
  ext i j
  obtain ⟨a,rfl⟩ := (companionOrder m d).surjective i
  obtain ⟨b,rfl⟩ := (companionOrder m d).surjective j
  rw [orderedCompanion,transported_apply]
  by_cases ha : a.1.val=0
  · by_cases hb : b.1.val=0
    · have ha' : a=zeroCopy hm a.2 := Prod.ext (Fin.ext ha) rfl
      have hb' : b=zeroCopy hm b.2 := Prod.ext (Fin.ext hb) rfl
      rw [ha',hb']
      change rawCompanion m t 0 (zeroCopy hm a.2) (zeroCopy hm b.2)=
        paddedMatrix (firstCopy hm) t (firstCopy hm a.2) (firstCopy hm b.2)
      rw [paddedMatrix_apply]
      simp [rawCompanion,zeroCopy_apply]
    · have hzero : paddedMatrix (firstCopy hm) t (companionOrder m d a) (companionOrder m d b)=0 := by
        by_contra h
        obtain ⟨c,e,_,he,_⟩ := paddedMatrix_support (firstCopy hm) t _ _ h
        have hb' : b=zeroCopy hm e := (companionOrder m d).injective he
        exact hb (by rw [hb']; rfl)
      simp [rawCompanion,ha,hb,hzero]
  · have hzero : paddedMatrix (firstCopy hm) t (companionOrder m d a) (companionOrder m d b)=0 := by
      by_contra h
      obtain ⟨c,e,hc,_,_⟩ := paddedMatrix_support (firstCopy hm) t _ _ h
      have ha' : a=zeroCopy hm c := (companionOrder m d).injective hc
      exact ha (by rw [ha']; rfl)
    simp [rawCompanion,ha,hzero]

/-- The exact selector identity is transported from the raw companion. -/
theorem orderedSelector_spec (hm : 2≤ m) (hd : d≤ m) (t : SquareMatrix d) (ht : t^d=0)
    (η : ℝ) (hη : 0<η) :
    aeval t (rawSelector m d η)=0 ∧ aeval (orderedCompanion m t η) (rawSelector m d η)=orderedDiagonal m t := by
  obtain ⟨h0,h1⟩ := rawSelector_spec hm hd t ht η hη
  refine ⟨h0,?_⟩
  rw [orderedCompanion,←transported_aeval,h1]
  rfl

/-- The multiplication needed by the simpler monomial selector: on the
zero-coupling copy the diagonal operator is exactly t. -/
theorem zeroCopy_mul_diagonal (hm : 0< m) (A B : SquareMatrix d) :
    paddedMatrix (zeroCopy hm) A*rawDiagonal m B=paddedMatrix (zeroCopy hm) (A*B) := by
  classical
  ext a b
  by_cases ha : a.1.val=0
  · by_cases hb : b.1.val=0
    · have ha' : a=zeroCopy hm a.2 := Prod.ext (Fin.ext ha) rfl
      have hb' : b=zeroCopy hm b.2 := Prod.ext (Fin.ext hb) rfl
      rw [ha',hb',paddedMatrix_apply,Matrix.mul_apply]
      -- Sum over the product; the diagonal in the copy coordinate retains
      -- exactly the zero copy of each old coordinate.
      rw [Fintype.sum_prod_type,Matrix.mul_apply]
      rw [Finset.sum_eq_single (⟨0,hm⟩ : Fin m)]
      · apply Finset.sum_congr rfl
        intro i _
        change paddedMatrix (zeroCopy hm) A (zeroCopy hm a.2) (zeroCopy hm i) * _ = _
        rw [paddedMatrix_apply]
        simp [rawDiagonal]
      · intro s _ hs
        apply Finset.sum_eq_zero
        intro i _
        simp [rawDiagonal,hs]
      · simp
    · have hright : paddedMatrix (zeroCopy hm) (A*B) a b=0 := by
        by_contra hn
        obtain ⟨i,j,_,he,_⟩ := paddedMatrix_support (zeroCopy hm) (A*B) a b hn
        exact hb (by rw [he]; rfl)
      rw [hright,Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro c _
      by_cases hc : paddedMatrix (zeroCopy hm) A a c=0
      · simp [hc]
      · obtain ⟨i,j,_,rfl,_⟩ := paddedMatrix_support (zeroCopy hm) A a c hc
        have hn : (zeroCopy hm j).1≠b.1 := by intro he; exact hb (by rw [←he]; rfl)
        simp only [rawDiagonal,if_neg hn,mul_zero]
  · have hright : paddedMatrix (zeroCopy hm) (A*B) a b=0 := by
      by_contra hn
      obtain ⟨i,j,he,_,_⟩ := paddedMatrix_support (zeroCopy hm) (A*B) a b hn
      exact ha (by rw [he]; rfl)
    rw [hright,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro c _
    have hz : paddedMatrix (zeroCopy hm) A a c=0 := by
      by_contra hn
      obtain ⟨i,j,he,_,_⟩ := paddedMatrix_support (zeroCopy hm) A a c hn
      exact ha (by rw [he]; rfl)
    simp [hz]

end Companion
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: PowerPatch.lean -/

/-! Finite power Split with a one-selector monomial patch. Instead of
raising W_± to k, use z^(j-1)h(z) for every allowed exponent j. This
retains the required power residue and simplifies the quantitative error.
Every constant is uniform over the two endpoint ideal balls. Uncompiled. -/
noncomputable section
open Polynomial
open scoped Matrix BigOperators ComplexOrder
namespace PositiveInvariantSubspace.LJW

section PolynomialBudget
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def rawPolyCost (p : ℂ[X]) : ℝ := ∑ j ∈ p.support, (j:ℝ)*‖p.coeff j‖

theorem rawPolyCost_nonneg (p : ℂ[X]) : 0≤ rawPolyCost p := by
  unfold rawPolyCost
  exact Finset.sum_nonneg (fun j _=> by positivity)

theorem endpoint_aeval_sub (w : ι→ℝ) (hw : ∀ i,0≤ w i) (A B : Matrix ι ι ℂ)
    (hA : EndpointBound w A 1) (hB : EndpointBound w B 1)
    (ε : ℝ) (he : EndpointBound w (A-B) ε) (p : ℂ[X]) :
    EndpointBound w (aeval A p-aeval B p) (rawPolyCost p*ε) := by
  rw [matrix_aeval_support,matrix_aeval_support,←Finset.sum_sub_distrib,rawPolyCost,Finset.sum_mul]
  simp_rw [←smul_sub]
  apply endpoint_sum _ w hw
  intro j _
  have h := endpoint_smul w (A^j-B^j) (p.coeff j) ((j:ℝ)*ε)
    (endpoint_pow_sub w hw A B hA hB ε he j)
  convert h using 1 <;> ring

theorem endpoint_subtract (w : ι→ℝ) (hw : ∀ i,0≤ w i) (A B : Matrix ι ι ℂ)
    (a b : ℝ) (hA : EndpointBound w A a) (hB : EndpointBound w B b) :
    EndpointBound w (A-B) (a+b) := by
  have hn : EndpointBound w (-B) b := by
    simpa using endpoint_smul w B (-1:ℂ) b hB
  simpa only [sub_eq_add_neg] using endpoint_add w hw A (-B) a b hA hn

/-- Normalize using the certified error, not an unattested operator norm.
The normalization is uniform over all test matrices. -/
theorem endpoint_normalize_patch (w : ι→ℝ) (hw : ∀ i,0≤ w i)
    (G F : Matrix ι ι ℂ) (ε : ℝ) (hε : 0≤ε)
    (hF : EndpointBound w F 1) (hG : EndpointBound w (G-F) ε) :
    let z : ℂ := (((1+ε)⁻¹:ℝ):ℂ)
    EndpointBound w (z • G) 1 ∧ EndpointBound w (z • G-F) (2*ε) := by
  dsimp only
  let r : ℝ := (1+ε)⁻¹
  have hr : 0< r := inv_pos.mpr (by linarith)
  have hr1 : r≤1 := by
    dsimp [r]
    rw [←one_div,div_le_iff₀ (by linarith : 0<1+ε)]
    linarith
  have hrε : r*(1+ε)=1 := inv_mul_cancel₀ (by linarith)
  have hG' : EndpointBound w G (1+ε) := by
    have h := endpoint_add w hw F (G-F) 1 ε hF hG
    rw [show F+(G-F)=G by abel] at h
    exact h
  constructor
  · have h := endpoint_smul w G (r:ℂ) (1+ε) hG'
    rw [Complex.norm_real,Real.norm_of_nonneg hr.le,hrε] at h
    exact h
  · have h1 := endpoint_smul w (G-F) (r:ℂ) ε hG
    rw [Complex.norm_real,Real.norm_of_nonneg hr.le] at h1
    have h2 := endpoint_smul w F ((r-1:ℝ):ℂ) 1 hF
    rw [Complex.norm_real,Real.norm_of_nonpos (by linarith : r-1≤0),mul_one] at h2
    have hs := endpoint_add w hw _ _ _ _ h1 h2
    rw [show (r:ℂ) • (G-F)+((r-1:ℝ):ℂ) • F=(r:ℂ) • G-F by
      push_cast; module] at hs
    have hsmall : r*ε+ -(r-1)≤2*ε := by
      have hrsmall : r*ε≤ε := by simpa using mul_le_mul_of_nonneg_right hr1 hε
      nlinarith [hrε,hrsmall]
    exact endpoint_mono hw hs hsmall
end PolynomialBudget

/-- Polynomials in t^k with no terms of degree 0 or k. -/
def PowerSupported (k : ℕ) (p : ℂ[X]) : Prop :=
  ∀ n, p.coeff n≠0→2*k≤ n ∧ k∣n

def goodDegrees (k d : ℕ) : Finset (Fin d) :=
  Finset.univ.filter (fun j=>2*k≤ j.val ∧ k∣j.val)

theorem goodDegrees_spec {k d : ℕ} {j : Fin d} :
    j∈goodDegrees k d ↔ 2*k≤ j.val ∧ k∣j.val := by simp [goodDegrees]

def patchMonomial (h : ℂ[X]) (j : ℕ) : ℂ[X] := X^(j-1)*h

theorem patchMonomial_expansion (h : ℂ[X]) (j : ℕ) :
    patchMonomial h j=∑ n ∈ h.support,C (h.coeff n)*X^(j-1+n) := by
  unfold patchMonomial
  conv_lhs => rw [h.as_sum_support_C_mul_X_pow]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [pow_add]
  ring

theorem patchMonomial_supported (h : ℂ[X]) (j k K : ℕ) (hk : 0< k) (hkK : k∣K)
    (hj : 2*k≤ j ∧ k∣j)
    (hh : ∀ n, h.coeff n≠0→1≤ n ∧ K∣n-1) :
    PowerSupported k (patchMonomial h j) := by
  intro n hn
  have hn' : ∃ t∈h.support, j-1+t=n := by
    by_contra! hf
    apply hn
    rw [patchMonomial_expansion,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro t ht
    simp [coeff_C_mul_X_pow,hf t ht,(hf t ht).symm]
  obtain ⟨t,ht,rfl⟩ := hn'
  obtain ⟨ht1,htK⟩ := hh t (mem_support_iff.mp ht)
  have he : j-1+t=j+(t-1) := by omega
  rw [he]
  exact ⟨by omega,dvd_add hj.2 (dvd_trans hkK htK)⟩

theorem powerSupported_add {k : ℕ} {p q : ℂ[X]} (hp : PowerSupported k p) (hq : PowerSupported k q) :
    PowerSupported k (p+q) := by
  intro n hn
  by_cases h : p.coeff n=0
  · exact hq n (by simpa [h] using hn)
  · exact hp n h

theorem powerSupported_C_mul {k : ℕ} (z : ℂ) (p : ℂ[X]) (hp : PowerSupported k p) :
    PowerSupported k (C z*p) := by
  intro n hn
  exact hp n (by intro hz; exact hn (by simp [coeff_C_mul,hz]))

theorem powerSupported_sum {k : ℕ} {α : Type*} (s : Finset α) (p : α→ℂ[X])
    (hp : ∀ i∈s,PowerSupported k (p i)) : PowerSupported k (∑ i ∈ s,p i) := by
  classical
  intro n hn
  by_contra h
  apply hn
  rw [finsetSum_coeff]
  exact Finset.sum_eq_zero (fun i hi=> by by_contra hz; exact h (hp i hi n hz))

theorem powerSupported_X_pow (k j : ℕ) (hj : 2*k≤ j ∧ k∣j) : PowerSupported k (X^j : ℂ[X]) := by
  intro n hn
  have h : n=j := by by_contra h; exact hn (by simp [coeff_X_pow,h,Ne.symm h])
  simpa [h] using hj

/-- The actual supported patch polynomial. Both arrays are indexed by the
old dimension, not by the later (much larger) separator dimension. -/
def powerPatch {d : ℕ} (k : ℕ) (h : ℂ[X]) (a b : Fin d→ℂ) : ℂ[X] :=
  ∑ j ∈ goodDegrees k d, (C (a j)*X^j.val+C (b j-a j)*patchMonomial h j.val)

theorem powerPatch_supported {d : ℕ} (k K : ℕ) (hk : 0< k) (hkK : k∣K)
    (h : ℂ[X]) (hh : ∀ n,h.coeff n≠0→1≤ n ∧ K∣n-1) (a b : Fin d→ℂ) :
    PowerSupported k (powerPatch k h a b) := by
  apply powerSupported_sum
  intro j hj
  exact powerSupported_add (powerSupported_C_mul _ _ (powerSupported_X_pow _ _ (goodDegrees_spec.mp hj)))
    (powerSupported_C_mul _ _ (patchMonomial_supported h j.val k K hk hkK (goodDegrees_spec.mp hj) hh))

/-- No compactness assumption on the later matrix is needed: all coefficients
are controlled by the old matrix's actual first-column triangular system. -/
def powerColumn {d : ℕ} (t : SquareMatrix d) (hd : 0< d) : (Fin d→ℂ)→ₗ[ℂ](Fin d→ℂ) where
  toFun a := fun i=>∑ j : Fin d,a j*(t^j.val) i ⟨0,hd⟩
  map_add' := by
    intro a b; funext i
    simp [add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro z a; funext i
    simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc,RingHom.id_apply]

theorem powerColumn_injective {d : ℕ} (t : SquareMatrix d) (hd : 0< d)
    (hl : LowerWidth t 1) (hs : ∀ i j : Fin d,i.val=j.val+1→t i j≠0) :
    Function.Injective (powerColumn t hd) := by
  classical
  intro a b he
  have hzero : powerColumn t hd (a-b)=0 := by rw [map_sub,he,sub_self]
  let u := a-b
  have hh (n : ℕ) : ∀ i : Fin d,i.val=n→u i=0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      have hzi : (∑ j : Fin d,u j*(t^j.val) i ⟨0,hd⟩)=0 := congrFun hzero i
      rw [Finset.sum_eq_single i] at hzi
      · exact (mul_eq_zero.mp hzi).resolve_right (lowerWidth_boundary_ne t hl hs i.val i ⟨0,hd⟩ (by simp))
      · intro j _ hji
        by_cases hj : j.val< n
        · rw [ih j.val hj j rfl,zero_mul]
        · have hlt : i.val< j.val := by
            have hne : j.val≠i.val := fun h=> hji (Fin.ext h)
            omega
          rw [lowerWidth_pow t hl j.val i ⟨0,hd⟩ (by simpa using hlt),mul_zero]
      · simp
  apply sub_eq_zero.mp
  funext i
  exact hh i.val i rfl

def arrayEval {d : ℕ} (t : SquareMatrix d) (a : Fin d→ℂ) : SquareMatrix d :=
  ∑ j : Fin d,a j • t^j.val

theorem arrayEval_column {d : ℕ} (t : SquareMatrix d) (hd : 0< d) (a : Fin d→ℂ) (i : Fin d) :
    arrayEval t a i ⟨0,hd⟩=powerColumn t hd a i := by
  simp [arrayEval,powerColumn,Matrix.sum_apply]

theorem arrayEval_coeff_uniform {d : ℕ} (t : SquareMatrix d) (hd : 0< d)
    (hl : LowerWidth t 1) (hs : ∀ i j : Fin d,i.val=j.val+1→t i j≠0) :
    ∃ C : ℝ,0< C ∧ ∀ w a, EndpointBound w (arrayEval t a) 1→coeffL1 a≤ C := by
  obtain ⟨c,hc,hbound⟩ := coeffL1_linear_lower (powerColumn t hd) (powerColumn_injective t hd hl hs)
  refine ⟨1+(d:ℝ)/c,by positivity,?_⟩
  intro w a ha
  have hentry (i : Fin d) : ‖arrayEval t a i ⟨0,hd⟩‖≤1 :=
    (Finset.single_le_sum (fun j _=> norm_nonneg (arrayEval t a i j)) (Finset.mem_univ _)).trans (ha.2.1 i)
  have hh : coeffL1 (powerColumn t hd a)≤ d := by
    unfold coeffL1
    calc
      _ ≤ ∑ _i : Fin d,(1:ℝ) := Finset.sum_le_sum (fun i _=> by rw [←arrayEval_column]; exact hentry i)
      _ = _ := by simp
  have hb := (hbound a).trans hh
  have ha' : coeffL1 a≤(d:ℝ)/c := by
    rw [le_div_iff₀ hc,mul_comm]
    exact hb
  linarith

section Error
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Sum the two coefficient arrays over any common set of allowed indices.
If the individual monomial approximants have error e, the complete raw
patch costs at most e times the actual coefficient mass. -/
theorem powerPatch_error {d : ℕ} (w : ι→ℝ) (hw : ∀ i,0≤ w i)
    (S : Matrix ι ι ℂ) (k : ℕ) (h : ℂ[X]) (a b : Fin d→ℂ)
    (Fminus Fplus : Fin d→Matrix ι ι ℂ) (e C0 : ℝ) (he : 0≤ e) (hC0 : 0≤ C0)
    (ha : coeffL1 a≤ C0) (hb : coeffL1 b≤ C0)
    (hR : ∀ j∈goodDegrees k d,EndpointBound w
      (aeval S (patchMonomial h j.val)-Fplus j) e)
    (hL : ∀ j∈goodDegrees k d,EndpointBound w
      (S^j.val-aeval S (patchMonomial h j.val)-Fminus j) e) :
    EndpointBound w (aeval S (powerPatch k h a b)-
      (∑ j ∈ goodDegrees k d,(a j • Fminus j+b j • Fplus j))) (2*C0*e) := by
  let E := fun j : Fin d=> S^j.val-aeval S (patchMonomial h j.val)-Fminus j
  let F := fun j : Fin d=> aeval S (patchMonomial h j.val)-Fplus j
  have hidentity : aeval S (powerPatch k h a b)-
      (∑ j ∈ goodDegrees k d,(a j • Fminus j+b j • Fplus j))=
      ∑ j ∈ goodDegrees k d,(a j • E j+b j • F j) := by
    unfold powerPatch
    simp only [map_sum,map_add,map_mul,map_pow,aeval_C,aeval_X,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,one_mul,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [E,F]
    module
  rw [hidentity]
  have h := endpoint_sum (goodDegrees k d) w hw
    (fun j=> a j • E j+b j • F j) (fun j=>‖a j‖*e+‖b j‖*e)
    (fun j hj=> endpoint_add w hw _ _ _ _
      (endpoint_smul w _ (a j) e (hL j hj)) (endpoint_smul w _ (b j) e (hR j hj)))
  apply endpoint_mono hw h
  have h1 : (∑ j ∈ goodDegrees k d,‖a j‖)≤ C0 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=> norm_nonneg (a i))).trans ha
  have h2 : (∑ j ∈ goodDegrees k d,‖b j‖)≤ C0 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=> norm_nonneg (b i))).trans hb
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul]
  nlinarith [mul_le_mul_of_nonneg_right h1 he,mul_le_mul_of_nonneg_right h2 he]

/-- Actual monomial right-copy error. The large η-dependent polynomial
cost multiplies only the later S−V tolerance. The earlier η budget is
multiplied by the FIXED selector target bound M, not by that cost. -/
theorem patchMonomial_error (w : ι→ℝ) (hw : ∀ i,0≤ w i)
    (S V X Y Rj : Matrix ι ι ℂ) (h : ℂ[X]) (j : ℕ)
    (hS : EndpointBound w S 1) (hV : EndpointBound w V 1) (hX : EndpointBound w X 1)
    (M e0 e1 : ℝ) (hY : EndpointBound w Y M)
    (h0 : EndpointBound w (V-X) e0) (h1 : EndpointBound w (S-V) e1)
    (hsel : aeval V h=Y) (hj : X^(j-1)*Y=Rj) :
    EndpointBound w (aeval S (patchMonomial h j)-Rj)
      (rawPolyCost (patchMonomial h j)*e1+((j-1:ℕ):ℝ)*e0*M) := by
  have hpoly := endpoint_aeval_sub w hw S V hS hV e1 h1 (patchMonomial h j)
  have hmul := endpoint_mul w hw (V^(j-1)-X^(j-1)) Y _ M
    (endpoint_pow_sub w hw V X hV hX e0 h0 (j-1)) hY
  rw [sub_mul,hj] at hmul
  have he : aeval V (patchMonomial h j)=V^(j-1)*Y := by simp [patchMonomial,hsel]
  rw [←he] at hmul
  exact endpoint_triangle w hw _ _ _ _ _ hpoly hmul

end Error
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: CompanionSplit.lean -/

/-! The two-copy polynomial Split applied to the actual companion and
weighted coordinate blocks. This uses the one-selector monomial formula,
so the old coefficient bounds do not depend on the selector parameter.
The new proof bodies are uncompiled. -/
noncomputable section
open Polynomial
open scoped Matrix BigOperators ComplexOrder
namespace PositiveInvariantSubspace.LJW

section Disjoint
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

theorem paddedMatrix_row_zero (e : ι↪τ) (A : Matrix ι ι ℂ) (i : τ)
    (hi : i∉Set.range e) (j : τ) : paddedMatrix e A i j=0 := by
  by_contra h
  obtain ⟨a,b,ha,_,_⟩ := paddedMatrix_support e A i j h
  exact hi ⟨a,ha.symm⟩

theorem paddedMatrix_col_zero (e : ι↪τ) (A : Matrix ι ι ℂ) (j : τ)
    (hj : j∉Set.range e) (i : τ) : paddedMatrix e A i j=0 := by
  by_contra h
  obtain ⟨a,b,_,hb,_⟩ := paddedMatrix_support e A i j h
  exact hj ⟨b,hb.symm⟩

/-- Disjoint blocks cost a maximum of their endpoint bounds, not their
sum. This is valid for actual unequal physical cell weights. -/
theorem paddedPair_endpoint (e : ι↪τ) (f : κ↪τ) (h : ∀ i j,e i≠f j)
    (w : τ→ℝ) (hw : ∀ i,0≤ w i) (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) (M : ℝ)
    (hA : EndpointBound (fun i=> w (e i)) A M)
    (hB : EndpointBound (fun i=> w (f i)) B M) :
    EndpointBound w (paddedMatrix e A+paddedMatrix f B) M := by
  classical
  have ha := paddedMatrix_endpoint e w hw A M hA
  have hb := paddedMatrix_endpoint f w hw B M hB
  refine ⟨ha.1,?_,?_⟩
  · intro i
    by_cases hi : i∈Set.range e
    · obtain ⟨a,rfl⟩ := hi
      have hf : e a∉Set.range f := fun ⟨b,hb⟩=> h a b hb.symm
      simpa only [Matrix.add_apply,paddedMatrix_row_zero f B (e a) hf,add_zero] using ha.2.1 (e a)
    · simpa only [Matrix.add_apply,paddedMatrix_row_zero e A i hi,zero_add] using hb.2.1 i
  · intro j
    by_cases hj : j∈Set.range e
    · obtain ⟨a,rfl⟩ := hj
      have hf : e a∉Set.range f := fun ⟨b,hb⟩=> h a b hb.symm
      simpa only [Matrix.add_apply,paddedMatrix_col_zero f B (e a) hf,add_zero] using ha.2.2 (e a)
    · simpa only [Matrix.add_apply,paddedMatrix_col_zero e A j hj,zero_add] using hb.2.2 j

/-- Transport a corner along a genuine equivalence. -/
theorem transported_paddedMatrix (e : ι↪κ) (f : κ≃τ) (A : Matrix ι ι ℂ) :
    transported f (paddedMatrix e A)=paddedMatrix (e.trans f.toEmbedding) A := by
  ext i j
  obtain ⟨i,rfl⟩ := f.surjective i
  obtain ⟨j,rfl⟩ := f.surjective j
  rw [transported_apply]
  by_cases h : paddedMatrix e A i j=0
  · rw [h]
    by_contra hn
    obtain ⟨a,b,ha,hb,_⟩ := paddedMatrix_support (e.trans f.toEmbedding) A (f i) (f j) (Ne.symm hn)
    have hi : i=e a := f.injective ha
    have hj : j=e b := f.injective hb
    rw [hi,hj,paddedMatrix_apply] at h
    apply hn
    rw [hi,hj]
    exact h.symm.trans (paddedMatrix_apply (e.trans f.toEmbedding) A a b).symm
  · obtain ⟨a,b,rfl,rfl,_⟩ := paddedMatrix_support e A i j h
    rw [paddedMatrix_apply]
    exact (paddedMatrix_apply (e.trans f.toEmbedding) A a b).symm

end Disjoint

section ActualCopies
variable {D d m : ℕ} (e : Fin d↪Fin D) (f : Fin (d*m)↪Fin D)

def plusCopy (hm : 0< m) : Fin d↪Fin D := (firstCopy hm).trans f

def companionBase (t : SquareMatrix d) (η : ℝ) : SquareMatrix D :=
  paddedMatrix e t+paddedMatrix f (orderedCompanion m t η)

def twoCopyBase (hm : 0< m) (t : SquareMatrix d) : SquareMatrix D :=
  paddedMatrix e t+paddedMatrix (plusCopy f hm) t

def companionSelectorTarget (t : SquareMatrix d) : SquareMatrix D :=
  paddedMatrix f (orderedDiagonal m t)

theorem plusCopy_separate (h : ∀ i j,e i≠f j) (hm : 0< m) :
    ∀ i j,e i≠plusCopy f hm j := fun i j=> h i (firstCopy hm j)

theorem companionBase_zero (hm : 0< m) (t : SquareMatrix d) :
    companionBase e f t 0=twoCopyBase e f hm t := by
  simp only [companionBase,twoCopyBase,orderedCompanion_zero hm,paddedMatrix_comp,plusCopy]

theorem companionBase_selector (h : ∀ i j,e i≠f j) (t : SquareMatrix d)
    (hm : 2≤ m) (hd : d≤ m) (ht : t^d=0) (η : ℝ) (hη : 0<η) :
    aeval (companionBase e f t η) (rawSelector m d η)=companionSelectorTarget f t := by
  have hconst : (rawSelector m d η).coeff 0=0 := by
    apply rawSelector_coeff_zero
    intro j _; omega
  obtain ⟨hl,hr⟩ := orderedSelector_spec hm hd t ht η hη
  rw [companionBase,paddedPair_eval e f h _ _ _ hconst,hl,hr,paddedMatrix_zero,zero_add]
  rfl

theorem ordered_firstCopy_mul_diagonal (hm : 0< m) (A B : SquareMatrix d) :
    paddedMatrix (firstCopy hm) A*orderedDiagonal m B=paddedMatrix (firstCopy hm) (A*B) := by
  unfold orderedDiagonal firstCopy
  rw [←transported_paddedMatrix,←transported_mul,zeroCopy_mul_diagonal hm,transported_paddedMatrix]

/-- For every positive n the selected part of x^n Y is exactly the plus
copy of t^(n+1). Note n=0 is excluded: all diagonal companion copies then
survive. The monomial patch always has j≥2, so n=j−1>0. -/
theorem twoCopy_selector_power (h : ∀ i j,e i≠f j) (hm : 0< m)
    (t : SquareMatrix d) (n : ℕ) (hn : 0< n) :
    (twoCopyBase e f hm t)^n*companionSelectorTarget f t=paddedMatrix (plusCopy f hm) (t^(n+1)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold twoCopyBase companionSelectorTarget
  rw [paddedPair_pow_succ e (plusCopy f hm) (plusCopy_separate e f h hm),add_mul,
    paddedMatrix_disjoint_mul e f h,zero_add]
  unfold plusCopy
  rw [←paddedMatrix_comp,←paddedMatrix_mul,ordered_firstCopy_mul_diagonal hm,paddedMatrix_comp,←pow_succ]

/-- The full companion-base error comes only from the plus block; no
additional factor in the number of inactive companion copies is charged. -/
theorem companionBase_difference (hm : 0< m) (t : SquareMatrix d) (η : ℝ) :
    companionBase e f t η-twoCopyBase e f hm t=
      paddedMatrix f (orderedCompanion m t η-orderedCompanion m t 0) := by
  rw [←companionBase_zero e f hm t,companionBase,companionBase,paddedMatrix_sub]
  abel

end ActualCopies

/-- All finite coefficient arrays of degree below d with their exact
power support. The cutoff has no effect when the old matrix is nilpotent. -/
def PowerArray {d : ℕ} (k : ℕ) (a : Fin d→ℂ) : Prop :=
  ∀ j,a j≠0→j∈goodDegrees k d

theorem arrayEval_restrict {d : ℕ} (t : SquareMatrix d) (k : ℕ) (a : Fin d→ℂ) (ha : PowerArray k a) :
    arrayEval t a=∑ j ∈ goodDegrees k d,a j • t^j.val := by
  unfold arrayEval
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have hz : a j=0 := by by_contra h; exact hj (ha j h)
  simp [hz]

/-- The concrete uniform Split approximation, expressed on the actual
full matrices and actual weights. The coefficient bound is obtained from
the old matrix, not from S or η. The polynomial parameters are chosen in
an order that makes the possibly enormous η-dependent cost harmless. -/
theorem companion_power_split {D d m : ℕ} (e : Fin d↪Fin D) (f : Fin (d*m)↪Fin D)
    (hsep : ∀ i j,e i≠f j) (hm : 2≤ m) (hd : 0< d) (hdm : d≤ m)
    (K : ℕ) (hK : 0< K) (hmK : K∣m-1)
    (t : SquareMatrix d) (ht : LowerWidth t 1) (hsub : ∀ i j : Fin d,i.val=j.val+1→t i j≠0)
    (w : Fin D→ℝ) (hw : ∀ i,0≤ w i) (γ : ℝ) (hγ : 0<γ)
    (M : ℝ) (hY : EndpointBound w (companionSelectorTarget f t) M)
    (hx : EndpointBound w (twoCopyBase e f (show 0< m by omega) t) 1) :
    ∃ ε0 : ℝ,0<ε0 ∧ ∀ η : ℝ,0<η→
      EndpointBound w (companionBase e f t η-twoCopyBase e f (show 0< m by omega) t) ε0→
      EndpointBound w (companionBase e f t η) 1→
      ∃ ε1 : ℝ,0<ε1 ∧ ∀ S : SquareMatrix D,EndpointBound w S 1→
        EndpointBound w (S-companionBase e f t η) ε1→
        ∀ k,0< k→k∣K→∀ a b : Fin d→ℂ,PowerArray k a→PowerArray k b→
          EndpointBound (fun i=> w (e i)) (arrayEval t a) 1→
          EndpointBound (fun i=> w (plusCopy f (show 0< m by omega) i)) (arrayEval t b) 1→
          ∃ q : ℂ[X],PowerSupported k q ∧ EndpointBound w (aeval S q) 1 ∧
            EndpointBound w (aeval S q-(paddedMatrix e (arrayEval t a)+
              paddedMatrix (plusCopy f (show 0< m by omega)) (arrayEval t b))) γ := by
  let hm0 : 0< m := by omega
  obtain ⟨C0,hC0,hcoef⟩ := arrayEval_coeff_uniform t hd ht hsub
  let e0 := γ/(8*C0+1)
  have he0 : 0< e0 := div_pos hγ (by linarith)
  let U := ((d:ℝ)+1)*(M+1)
  have hU : 0< U := by dsimp [U]; have := hY.1; positivity
  let ε0 := e0/(4*U)
  have hε0 : 0<ε0 := div_pos he0 (by positivity)
  refine ⟨ε0,hε0,?_⟩
  intro η hη hclose hV
  let X0 := twoCopyBase e f hm0 t
  let V := companionBase e f t η
  let h := rawSelector m d η
  let C1 := 1+∑ j : Fin d,rawPolyCost (patchMonomial h j.val)
  have hC1 : 0< C1 := by dsimp [C1]; have h:=Finset.sum_nonneg (fun j (_ : j∈(Finset.univ : Finset (Fin d)))=> rawPolyCost_nonneg (patchMonomial h j.val)); linarith
  let ε1 := e0/(4*(C1+U))
  have hε1 : 0<ε1 := div_pos he0 (by positivity)
  refine ⟨ε1,hε1,?_⟩
  intro S hS hSV k hk hkK a b ha hb hab hbb
  let Fm : Fin d→SquareMatrix D := fun j=> paddedMatrix e (t^j.val)
  let Fp : Fin d→SquareMatrix D := fun j=> paddedMatrix (plusCopy f hm0) (t^j.val)
  have hηbudget : U*ε0=e0/4 := by dsimp [ε0]; field_simp [hU.ne']
  have hRbudget : (C1+U)*ε1=e0/4 := by dsimp [ε1]; field_simp [show C1+U≠0 by positivity]
  have hmon (j : Fin d) (hj : j∈goodDegrees k d) :
      EndpointBound w (aeval S (patchMonomial h j.val)-Fp j) (e0/2) := by
    have hjp : 0< j.val-1 := by have := (goodDegrees_spec.mp hj).1; omega
    have heq : X0^(j.val-1)*companionSelectorTarget f t=Fp j := by
      rw [twoCopy_selector_power e f hsep hm0 t _ hjp,Nat.sub_add_cancel (by omega : 1≤ j.val)]
    have hcost : rawPolyCost (patchMonomial h j.val)≤ C1 := by
      exact (Finset.single_le_sum (fun l _=> rawPolyCost_nonneg (patchMonomial h l.val)) (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
    have hjM : ((j.val-1:ℕ):ℝ)*M≤ U := by
      have hjd : ((j.val-1:ℕ):ℝ)≤ d := by exact_mod_cast (Nat.sub_le j.val 1).trans j.isLt.le
      have hM := hY.1
      dsimp [U]
      nlinarith [mul_le_mul_of_nonneg_right hjd hM]
    have hh := patchMonomial_error w hw S V X0 (companionSelectorTarget f t) (Fp j) h j.val
      hS hV hx M ε0 ε1 hY hclose hSV
      (companionBase_selector e f hsep t hm hdm (rawLower_nilpotent t ht) η hη) heq
    apply endpoint_mono hw hh
    nlinarith [mul_le_mul_of_nonneg_right hcost hε1.le,mul_le_mul_of_nonneg_right hjM hε0.le]
  have hleft (j : Fin d) (hj : j∈goodDegrees k d) :
      EndpointBound w (S^j.val-aeval S (patchMonomial h j.val)-Fm j) e0 := by
    have hjp : 0< j.val := by have := (goodDegrees_spec.mp hj).1; omega
    have hdecomp : X0^j.val=Fm j+Fp j := by
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hjp.ne'
      dsimp [X0,twoCopyBase,Fm,Fp]
      rw [hn,paddedPair_pow_succ e (plusCopy f hm0) (plusCopy_separate e f hsep hm0)]
    have hSX := endpoint_triangle w hw S V X0 ε1 ε0 hSV hclose
    have hpow := endpoint_pow_sub w hw S X0 hS hx (ε1+ε0) hSX j.val
    have hneg : EndpointBound w (Fp j-aeval S (patchMonomial h j.val)) (e0/2) := by
      have hh := endpoint_smul w _ (-1:ℂ) _ (hmon j hj)
      simpa [neg_sub] using hh
    have hsum := endpoint_add w hw _ _ _ _ hpow hneg
    rw [hdecomp,show S^j.val-(Fm j+Fp j)+(Fp j-aeval S (patchMonomial h j.val))=
      S^j.val-aeval S (patchMonomial h j.val)-Fm j by abel] at hsum
    apply endpoint_mono hw hsum
    have hjU : (j.val:ℝ)≤ U := by
      have hjd : (j.val:ℝ)≤ d := by exact_mod_cast j.isLt.le
      dsimp [U]
      nlinarith [hY.1,mul_nonneg (show 0≤(d:ℝ) by positivity) hY.1]
    nlinarith [mul_le_mul_of_nonneg_right hjU hε0.le,mul_le_mul_of_nonneg_right hjU hε1.le]
  let F := paddedMatrix e (arrayEval t a)+paddedMatrix (plusCopy f hm0) (arrayEval t b)
  have hF : EndpointBound w F 1 := paddedPair_endpoint e (plusCopy f hm0)
    (plusCopy_separate e f hsep hm0) w hw _ _ 1 hab hbb
  have hFsum : (∑ j ∈ goodDegrees k d,(a j • Fm j+b j • Fp j))=F := by
    dsimp [F,Fm,Fp]
    rw [arrayEval_restrict t k a ha,arrayEval_restrict t k b hb,paddedMatrix_sum,paddedMatrix_sum,Finset.sum_add_distrib]
    simp only [paddedMatrix_smul]
  have hraw := powerPatch_error w hw S k h a b Fm Fp e0 C0 he0.le hC0.le
    (hcoef _ _ hab) (hcoef _ _ hbb)
    (fun j hj=> endpoint_mono hw (hmon j hj) (by linarith)) hleft
  rw [hFsum] at hraw
  let E := 2*C0*e0
  have hE : 0≤ E := by dsimp [E]; positivity
  let z : ℂ := (((1+E)⁻¹:ℝ):ℂ)
  let q := C z*powerPatch k h a b
  have hq : aeval S q=z • aeval S (powerPatch k h a b) := by
    simp [q,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul]
  obtain ⟨hqb,hqe⟩ := endpoint_normalize_patch w hw (aeval S (powerPatch k h a b)) F E hE hF hraw
  refine ⟨q,?_,?_,?_⟩
  · apply powerSupported_C_mul
    apply powerPatch_supported k K hk hkK h
    intro n hn
    have hh := rawSelector_degrees hm hmK η n hn
    exact ⟨by omega,hh.2⟩
  · rw [hq]; exact hqb
  · rw [hq]
    apply endpoint_mono hw hqe
    have heq : e0*(8*C0+1)=γ := by dsimp [e0]; field_simp [show 8*C0+1≠0 by positivity]
    dsimp [E]
    nlinarith [mul_nonneg hC0.le he0.le]

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: ActualPowerStep.lean -/

/-! Actual finite construction for the integer-power family. The geometry
and its two prescribed copies are fixed before η, Q, R and κ. Both the
Split and Reach estimates are supplied by the earlier concrete lemmas;
no Reach or Split premise is imposed here. New uncompiled proof bodies.
This is not yet the infinite-tower or arbitrary-formal-jet theorem. -/
noncomputable section
open Polynomial
open scoped Matrix BigOperators ComplexOrder
namespace PositiveInvariantSubspace.LJW

namespace SeparatorData
variable {d b K : ℕ} (P : SeparatorData d b K)

def oldVertexEmbedding : Fin d↪P.Vertex := ⟨P.oldV,fun _ _ h=> Sum.inl.inj h⟩
def newVertexEmbedding : Fin b↪P.Vertex :=
  ⟨P.newV,fun _ _ h=> Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))⟩
def oldEmbedding (N : ℕ) (hN : 0< N) : Fin d↪Fin (P.dimension N) :=
  P.oldVertexEmbedding.trans (P.layoutEmbedding N hN)
def newEmbedding (N : ℕ) (hN : 0< N) : Fin b↪Fin (P.dimension N) :=
  P.newVertexEmbedding.trans (P.layoutEmbedding N hN)

@[simp] theorem oldEmbedding_val (N : ℕ) (hN : 0< N) (i : Fin d) :
    (P.oldEmbedding N hN i).val=i.val := rfl
@[simp] theorem newEmbedding_val (N : ℕ) (hN : 0< N) (i : Fin b) :
    (P.newEmbedding N hN i).val=P.offset N+i.val := rfl

theorem embeddings_separate (N : ℕ) (hN : 0< N) (i : Fin d) (j : Fin b) :
    P.oldEmbedding N hN i≠P.newEmbedding N hN j := by
  intro h
  have he := (P.layoutEmbedding N hN).injective h
  cases he

/-- Replace both end blocks while retaining the whole coordinate geometry.
Thus the actual finite weight vector is known before their parameters. -/
def withEnds (A : SquareMatrix d) (B : SquareMatrix b)
    (hA : LowerWidth A 1) (hB : LowerWidth B 1) : SeparatorData d b K where
  A:=A
  B:=B
  hd:=P.hd
  hb:=P.hb
  nilA:=rawLower_nilpotent A hA
  nilB:=rawLower_nilpotent B hB
  len:=P.len
  len_ge:=P.len_ge
  H:=P.H
  len_le:=P.len_le
  Q:=P.Q
  pad:=P.pad

/-- These simple identities avoid treating the new block as an arbitrary
matrix with a hypothesized selector. -/
theorem blockGraph_eq_pair : P.blockGraph=
    paddedMatrix P.oldVertexEmbedding P.A+paddedMatrix P.newVertexEmbedding P.B := by
  have ho (a : P.Vertex) (ha : a∉Set.range P.oldVertexEmbedding) (j : P.Vertex) :
      paddedMatrix P.oldVertexEmbedding P.A a j=0 := paddedMatrix_row_zero _ _ _ ha _
  have hn (a : P.Vertex) (ha : a∉Set.range P.newVertexEmbedding) (j : P.Vertex) :
      paddedMatrix P.newVertexEmbedding P.B a j=0 := paddedMatrix_row_zero _ _ _ ha _
  have hco (a : P.Vertex) (ha : a∉Set.range P.oldVertexEmbedding) (i : P.Vertex) :
      paddedMatrix P.oldVertexEmbedding P.A i a=0 := paddedMatrix_col_zero _ _ _ ha _
  have hcn (a : P.Vertex) (ha : a∉Set.range P.newVertexEmbedding) (i : P.Vertex) :
      paddedMatrix P.newVertexEmbedding P.B i a=0 := paddedMatrix_col_zero _ _ _ ha _
  have noOld (a : Internal P.len ⊕ (Fin b ⊕ Fin P.pad)) :
      Sum.inr a∉Set.range P.oldVertexEmbedding := by
    rintro ⟨i,h⟩; cases h
  have noNewOld (i : Fin d) : Sum.inl i∉Set.range P.newVertexEmbedding := by
    rintro ⟨j,h⟩; cases h
  have noNewInt (a : Internal P.len) : Sum.inr (Sum.inl a)∉Set.range P.newVertexEmbedding := by
    rintro ⟨j,h⟩; cases h
  have noNewPad (a : Fin P.pad) : Sum.inr (Sum.inr (Sum.inr a))∉Set.range P.newVertexEmbedding := by
    rintro ⟨j,h⟩; cases h
  ext i j
  rcases i with i|i
  · rw [Matrix.add_apply,hn _ (noNewOld i),add_zero]
    rcases j with j|j
    · change P.A i j=paddedMatrix P.oldVertexEmbedding P.A (P.oldVertexEmbedding i) (P.oldVertexEmbedding j)
      rw [paddedMatrix_apply]
    · rw [hco _ (noOld j)]; rfl
  · rw [Matrix.add_apply,ho _ (noOld i),zero_add]
    rcases i with a|i
    · rw [hn _ (noNewInt a)]; rfl
    · rcases i with i|i
      · rcases j with j|j
        · rw [hcn _ (noNewOld j)]; rfl
        · rcases j with a|j
          · rw [hcn _ (noNewInt a)]; rfl
          · rcases j with j|j
            · change P.B i j=paddedMatrix P.newVertexEmbedding P.B (P.newVertexEmbedding i) (P.newVertexEmbedding j)
              rw [paddedMatrix_apply]
            · rw [hcn _ (noNewPad j)]; rfl
      · rw [hn _ (noNewPad i)]; rfl

theorem baseMatrix_eq_pair (N : ℕ) (hN : 0< N) :
    P.baseMatrix N hN=paddedMatrix (P.oldEmbedding N hN) P.A+
      paddedMatrix (P.newEmbedding N hN) P.B := by
  unfold baseMatrix
  rw [P.blockGraph_eq_pair,paddedMatrix_add,paddedMatrix_comp,paddedMatrix_comp]
  rfl
end SeparatorData

section Bounds
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem endpoint_weight_half (w : ι→ℝ) (A : Matrix ι ι ℂ) (M : ℝ)
    (h : EndpointBound w A M) : EndpointBound (fun i=> w i/2) A M := by
  refine ⟨h.1,h.2.1,?_⟩
  intro j
  have hh := mul_le_mul_of_nonneg_right (h.2.2 j) (show 0≤(1/2:ℝ) by norm_num)
  convert hh using 1
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _; ring
  · ring

theorem endpoint_half_weight_reverse (w : ι→ℝ) (A : Matrix ι ι ℂ) (M : ℝ)
    (h : EndpointBound (fun i=> w i/2) A M) : EndpointBound w A M := by
  refine ⟨h.1,h.2.1,?_⟩
  intro j
  have hh := mul_le_mul_of_nonneg_right (h.2.2 j) (show 0≤(2:ℝ) by norm_num)
  convert hh using 1
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _; ring
  · ring

theorem endpoint_some_bound (w : ι→ℝ) (ω : ℝ) (hω : 0<ω) (hw : ∀ i,ω≤ w i)
    (A : Matrix ι ι ℂ) : ∃ M : ℝ,EndpointBound w A M := by
  let C : ℝ := 1+∑ i,∑ j,‖A i j‖
  have hC : 0≤ C := by dsimp [C]; positivity
  have he (i j : ι) : ‖A i j‖≤ C := by
    have h1 : ‖A i j‖≤∑ k,‖A i k‖ := Finset.single_le_sum (fun _ _=> norm_nonneg _) (Finset.mem_univ j)
    have h2 : (∑ k,‖A i k‖)≤∑ a,∑ k,‖A a k‖ :=
      Finset.single_le_sum (fun a _=> Finset.sum_nonneg (fun _ _=> norm_nonneg _)) (Finset.mem_univ i)
    exact h1.trans (h2.trans (by dsimp [C]; linarith))
  exact ⟨_,endpoint_uniform_entries w ω hω hw A C hC he⟩
end Bounds

/-- Entrywise domination of the inactive companion by the positive
companion. This is needed for positivity of the eventual tower increments. -/
theorem orderedCompanion_dominates_zero {m d : ℕ} (t : SquareMatrix d) (η : ℝ)
    (hη : 0≤η) (ht : ∀ i j,0≤ t i j) : ∀ i j,orderedCompanion m t 0 i j≤ orderedCompanion m t η i j := by
  intro i j
  obtain ⟨a,rfl⟩ := (companionOrder m d).surjective i
  obtain ⟨b,rfl⟩ := (companionOrder m d).surjective j
  simp only [orderedCompanion,transported_apply,rawCompanion]
  have hηc : (0:ℂ)≤(η:ℂ) := by exact_mod_cast hη
  simp only [Complex.ofReal_zero,zero_mul,ite_self,add_zero]
  refine le_trans ?_ (le_add_of_nonneg_right ?_)
  · exact le_add_of_nonneg_right (by split <;> first | exact mul_nonneg hηc (ht _ _) | exact le_rfl)
  · split <;> first | exact hηc | exact le_rfl

/-- Order is retained by a zero extension. -/
theorem paddedMatrix_mono {ι τ : Type*} [Fintype ι] [Fintype τ]
    [DecidableEq ι] [DecidableEq τ] (e : ι↪τ) (A B : Matrix ι ι ℂ)
    (h : ∀ i j,A i j≤ B i j) : ∀ i j,paddedMatrix e A i j≤ paddedMatrix e B i j := by
  classical
  intro i j
  by_cases hi : i∈Set.range e
  · obtain ⟨a,rfl⟩ := hi
    by_cases hj : j∈Set.range e
    · obtain ⟨b,rfl⟩ := hj
      simpa only [paddedMatrix_apply] using h a b
    · rw [paddedMatrix_col_zero e A _ hj,paddedMatrix_col_zero e B _ hj]
  · rw [paddedMatrix_row_zero e A _ hi,paddedMatrix_row_zero e B _ hi]

/-- Construct the canonical separator with zero initial entries; only its
geometry is used. The given m will be chosen congruent to 1 mod N*K. -/
def powerGeometry (d m N K : ℕ) (hd : 0< d) (hm : 0< m) (hN : 0< N) (hK : 0< K) :
    SeparatorData d (d*m) K := canonicalSeparator N K hN hK 0 0 hd (Nat.mul_pos hd hm)
      (fun _ _ _=> rfl) (fun _ _ _=> rfl)

/-- Full-space test with actual old and plus copy masses (not the norm on
the larger new block). -/
def CopyPowerTest {d D K : ℕ} (N : ℕ) (e f : Fin d↪Fin D) (w : Fin D→ℝ)
    (a c V W : ℝ) (k : ℕ) (v u : Fin D→ℂ) : Prop :=
  0< k ∧ k∣K ∧ rawL1 w v≤ V ∧ rawL1 w u≤ W ∧
  a≤ rawL1 (fun i=> w (e i)) (fun i=> v (e i)) ∧
  c≤ rawL1 (fun i=> w (f i)) (fun i=> u (f i)) ∧
  ∃ r : ℕ,(∀ i,v i≠0→Nat.ModEq (Nat.gcd N k) i.val r) ∧
    (∀ i,u i≠0→Nat.ModEq (Nat.gcd N k) i.val r)

theorem rawL1_subembedding {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (e : ι↪κ) (w : κ→ℝ) (u : κ→ℂ) (hw : ∀ i,0≤ w i) :
    rawL1 (fun i=> w (e i)) (fun i=> u (e i))≤ rawL1 w u := by
  classical
  unfold rawL1
  rw [←Finset.sum_map (f:=fun i=> w i*‖u i‖) (s:=Finset.univ) e]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _=> mul_nonneg (hw i) (norm_nonneg _))

/-- The finite power step with independently specified real cell weights.
The old matrix's actual endpoint bound is preserved up to a freely small
perturbation. Both families of tests are handled by the SAME S. The geometry
can be used by the raw Lebesgue tower before choosing any coefficients. -/
theorem actual_power_step {d m N K : ℕ} (hd : 0< d) (hm : 2≤ m) (hdm : d≤ m)
    (hN : 0< N) (hK : 0< K) (hdN : N∣d-1) (hmN : Nat.ModEq N m 1) (hmK : K∣m-1)
    (t : SquareMatrix d) (ht : LowerWidth t 1) (gt : GradedWidth t N 1)
    (pt : ∀ i j,0≤ t i j) (st : ∀ i j : Fin d,i.val=j.val+1→0< t i j)
    (wold : Fin d→ℝ) (M δ γ a c V W : ℝ)
    (hM : M<1) (htM : EndpointBound wold t M) (hδ : 0<δ) (hγ : 0<γ)
    (ha : 0< a) (hc : 0< c) (hV : 0≤ V) (hW : 0≤ W)
    (w : Fin ((powerGeometry d m N K hd (by omega) hN hK).dimension N)→ℝ)
    (ω : ℝ) (hω : 0<ω) (hw : ∀ i,ω≤ w i)
    (hwleft : ∀ i,w ((powerGeometry d m N K hd (by omega) hN hK).oldEmbedding N hN i)=wold i/2)
    (hwright : ∀ i,w (plusCopy ((powerGeometry d m N K hd (by omega) hN hK).newEmbedding N hN)
      (show 0< m by omega) i)=wold i/2) :
    let P := powerGeometry d m N K hd (show 0< m by omega) hN hK
    let e := P.oldEmbedding N hN
    let f := P.newEmbedding N hN
    let eplus := plusCopy f (show 0< m by omega)
    ∃ (S : SquareMatrix (P.dimension N)) (M' μ : ℝ),M'<1 ∧ 0<μ ∧
      EndpointBound w S M' ∧ EndpointBound w (S-twoCopyBase e f (show 0< m by omega) t) δ ∧
      (∀ i j,twoCopyBase e f (show 0< m by omega) t i j≤ S i j) ∧
      (∀ i j,0≤ S i j) ∧ LowerWidth S 1 ∧ GradedWidth S N 1 ∧
      (∀ i j : Fin (P.dimension N),i.val=j.val+1→0< S i j) ∧ S^(P.dimension N)=0 ∧
      (∀ k v u,CopyPowerTest (K:=K) N e eplus w a c V W k v u →
        ∃ (n : Fin (P.dimension N)) (z : ℂ),k∣n.val ∧ 2*k≤ n.val ∧
          ‖z‖≤1 ∧ EndpointBound w (z • S^n.val) 1 ∧
          μ≤(rawPair w ((z • S^n.val) *ᵥ v) u).re) ∧
      (∀ k,0< k→k∣K→∀ x y : Fin d→ℂ,PowerArray k x→PowerArray k y→
        EndpointBound wold (arrayEval t x) 1→EndpointBound wold (arrayEval t y) 1→
        ∃ q : ℂ[X],PowerSupported k q ∧ EndpointBound w (aeval S q) 1 ∧
          EndpointBound w (aeval S q-(paddedMatrix e (arrayEval t x)+paddedMatrix eplus (arrayEval t y))) γ) := by
  dsimp only
  let hm0 : 0< m := by omega
  let P := powerGeometry d m N K hd hm0 hN hK
  let D := P.dimension N
  let e := P.oldEmbedding N hN
  let f := P.newEmbedding N hN
  let eplus := plusCopy f hm0
  have hsep : ∀ i j,e i≠f j := P.embeddings_separate N hN
  have hsepplus := plusCopy_separate e f hsep hm0
  have hw0 : ∀ i,0≤ w i := fun i=> hω.le.trans (hw i)
  have hweightl : (fun i=> w (e i))=(fun i=> wold i/2) := funext hwleft
  have hweightr : (fun i=> w (eplus i))=(fun i=> wold i/2) := funext hwright
  have htL : EndpointBound (fun i=> w (e i)) t M := by rw [hweightl]; exact endpoint_weight_half wold t M htM
  have htR : EndpointBound (fun i=> w (eplus i)) t M := by rw [hweightr]; exact endpoint_weight_half wold t M htM
  let X0 := twoCopyBase e f hm0 t
  have hX : EndpointBound w X0 M := paddedPair_endpoint e eplus hsepplus w hw0 t t M htL htR
  obtain ⟨Ybound,hY⟩ := endpoint_some_bound w ω hω hw (companionSelectorTarget f t)
  obtain ⟨ε0,hε0,hsplit⟩ := companion_power_split e f hsep hm hd hdm K hK hmK t ht
    (fun i j h=>(st i j h).ne') w hw0 γ hγ Ybound hY (endpoint_mono hw0 hX hM.le)
  let ε := min ε0 (min (δ/2) ((1-M)/4))
  have hε : 0<ε := lt_min hε0 (lt_min (by linarith) (by linarith))
  have hεa : ε≤ε0 := min_le_left _ _
  have hεd : ε≤δ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεM : ε≤(1-M)/4 := (min_le_right _ _).trans (min_le_right _ _)
  let wr : Fin m×Fin d→ℝ := fun i=> w (f (companionOrder m d i))
  obtain ⟨η,hη,hηraw⟩ := rawCompanion_small t wr ω hω (fun i=> hw _) ε hε
  let B := orderedCompanion m t η
  obtain ⟨posB,lowerB,gradeB,subB⟩ := orderedCompanion_admissible hm hmN t η hη ht gt pt st
  have hηord : EndpointBound (fun i=> w (f i)) (B-orderedCompanion m t 0) (ε/2) := by
    have hh := transported_endpoint (companionOrder m d) (fun i=> w (f i))
      (rawCompanion m t η-rawCompanion m t 0) (ε/2) hηraw
    convert hh using 1
    ext i j; rfl
  have hB0 : EndpointBound (fun i=> w (f i)) (orderedCompanion m t 0) M := by
    rw [orderedCompanion_zero hm0]
    exact paddedMatrix_endpoint (firstCopy hm0) (fun i=> w (f i)) (fun i=> hw0 _) t M htR
  have hB : EndpointBound (fun i=> w (f i)) B (M+ε/2) := by
    have hh := endpoint_add (fun i=> w (f i)) (fun i=> hw0 _) _ _ M (ε/2) hB0 hηord
    rw [show orderedCompanion m t 0+(B-orderedCompanion m t 0)=B by abel] at hh
    exact hh
  let V0 := companionBase e f t η
  have hVclose : EndpointBound w (V0-X0) (ε/2) := by
    rw [companionBase_difference e f hm0 t η]
    exact paddedMatrix_endpoint f w hw0 _ _ hηord
  have hV0 : EndpointBound w V0 (M+ε/2) := by
    exact paddedPair_endpoint e f hsep w hw0 t B _
      (endpoint_mono (fun i=> hw0 _) htL (by linarith)) hB
  have hVstrict : M+ε/2<1 := by linarith
  have hVcontract := endpoint_mono hw0 hV0 hVstrict.le
  obtain ⟨ε1,hε1,hpatch⟩ := hsplit η hη (endpoint_mono hw0 hVclose (by linarith)) hVcontract
  let P1 := P.withEnds t B ht lowerB
  have hbase : P1.baseMatrix N hN=V0 := by rw [P1.baseMatrix_eq_pair]; rfl
  let δ1 := min ε1 (δ/2)
  have hδ1 : 0<δ1 := lt_min hε1 (by linarith)
  let C := separatorC d (d*m) K
  have hC : C≤ K*C := by simpa using Nat.mul_le_mul_right C (show 1≤ K by omega)
  have hdc : d+d*m≤ K*C := (show d+d*m≤ C by dsimp [C,separatorC]; omega).trans hC
  have hlen : P1.len=fun i=> gradedLength N K C i.val := rfl
  have hlo : ∀ i : Fin K,C≤ P1.len i := fun i=> separatorC_le_length d (d*m) N K hN hK i.val
  obtain ⟨S,M',μ,hM',hμ,hS,hSV,hDom,hpos,hLower,hGrade,hsub,hnil,hReach⟩ :=
    P1.finite_power_reach N C C hN hK hdc hlen hlo
      (by dsimp [C,separatorC]; omega) (by dsimp [C,separatorC]; omega)
      (by dsimp [C,separatorC]; omega) hdN (by change N∣0; simp)
      ht lowerB gt gradeB pt posB st subB w ω (M+ε/2) δ1 a c V W
      hω hw hVstrict hδ1 ha hc hV hW (endpoint_mono (fun i=> hw0 _) htL (by linarith)) hB
  rw [hbase] at hSV hDom
  change SquareMatrix D at S
  have hSX : EndpointBound w (S-X0) δ := endpoint_mono hw0
    (endpoint_triangle w hw0 S V0 X0 δ1 (ε/2) hSV hVclose)
    (by have : δ1 ≤ δ/2 := min_le_right ε1 (δ/2); linarith)
  have hDomX : ∀ i j,X0 i j≤ S i j := by
    intro i j
    unfold X0
    rw [←companionBase_zero e f hm0 t]
    exact (add_le_add_right (paddedMatrix_mono f (orderedCompanion m t 0) B
      (orderedCompanion_dominates_zero t η hη.le pt) i j) _).trans (hDom i j)
  refine ⟨S,M',μ,hM',hμ,hS,hSX,hDomX,hpos,hLower,hGrade,hsub,hnil,?_,?_⟩
  · intro k v u htest
    obtain ⟨hk,hkK,hv,hu,hleft,hright,r,hvG,huG⟩ := htest
    have hright' : c≤ rawL1 (fun i=> w (f i)) (fun i=> u (f i)) := hright.trans
      (rawL1_subembedding (firstCopy hm0) (fun i=> w (f i)) (fun i=> u (f i)) (fun i=> hw0 _))
    exact hReach k v u ⟨hk,hkK,hv,hu,hleft,hright',r,hvG,huG⟩
  · intro k hk hkK x y hx hy hxt hyt
    have hxl : EndpointBound (fun i=> w (e i)) (arrayEval t x) 1 := by
      rw [hweightl]; exact endpoint_weight_half _ _ _ hxt
    have hyr : EndpointBound (fun i=> w (eplus i)) (arrayEval t y) 1 := by
      rw [hweightr]; exact endpoint_weight_half _ _ _ hyt
    exact hpatch S (endpoint_mono hw0 hS hM'.le) (endpoint_mono hw0 hSV (min_le_left _ _))
      k hk hkK x y hx hy hxl hyr

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: PowerTowerGeometry.lean -/

/-! Fix the entire dimension and slot schedule independently of the
operator perturbations. The actual left/right copy embeddings from the
separator are used, not an arbitrary card-equivalence for those copies.
The complement may be enumerated arbitrarily since it is a fresh reserve.
New uncompiled proof bodies. -/
noncomputable section
open Polynomial
open scoped Matrix BigOperators ComplexOrder
namespace PositiveInvariantSubspace.LJW

/-- A dimension with last coordinate of grade zero. -/
abbrev GradedDimension (N : ℕ) := {d : ℕ // 0< d ∧ N∣d-1}

def towerCompanionSize (N K d : ℕ) : ℕ := 1+N*K*(d+1)

theorem towerCompanion_large (N K d : ℕ) (hN : 0< N) (hK : 0< K) :
    2≤ towerCompanionSize N K d ∧ d≤ towerCompanionSize N K d := by
  have hNK : 1≤ N*K := Nat.mul_pos hN hK
  have h := Nat.mul_le_mul_right (d+1) hNK
  simp only [one_mul] at h
  unfold towerCompanionSize
  omega

theorem towerCompanion_mod (N K d : ℕ) :
    Nat.ModEq N (towerCompanionSize N K d) 1 ∧ K∣towerCompanionSize N K d-1 := by
  have he : towerCompanionSize N K d-1=N*K*(d+1) := by unfold towerCompanionSize; omega
  have hn : N∣N*K*(d+1) := dvd_mul_of_dvd_left (dvd_mul_right N K) _
  constructor
  · unfold towerCompanionSize
    simpa only [add_comm 1] using hn.modEq_zero_nat.add_right 1
  · rw [he,Nat.mul_comm N K]
    exact dvd_mul_of_dvd_left (dvd_mul_right K N) _

def stageGeometry (N K : ℕ) (hN : 0< N) (hK : 0< K) (d : GradedDimension N) :
    SeparatorData d.val (d.val*towerCompanionSize N K d.val) K :=
  powerGeometry d.val (towerCompanionSize N K d.val) N K d.property.1
    (by have := (towerCompanion_large N K d.val hN hK).1; omega) hN hK

theorem stageGeometry_grows (N K : ℕ) (hN : 0< N) (hK : 0< K) (d : GradedDimension N) :
    2*d.val<(stageGeometry N K hN hK d).dimension N := by
  let P := stageGeometry N K hN hK d
  have hmul := Nat.mul_le_mul_left d.val (towerCompanion_large N K d.val hN hK).1
  have hD : 0< d.val := d.property.1
  unfold SeparatorData.dimension SeparatorData.offset SeparatorData.afterChains
  omega

theorem stageGeometry_dim_mod (N K : ℕ) (hN : 0< N) (hK : 0< K) (d : GradedDimension N) :
    Nat.ModEq N ((stageGeometry N K hN hK d).dimension N) 1 := by
  let P := stageGeometry N K hN hK d
  have hd := d.property.1
  have hm := d.property.2.modEq_zero_nat.add_right 1
  have hd1 : Nat.ModEq N d.val 1 := by simpa [Nat.sub_add_cancel (show 1≤ d.val by omega)] using hm
  have hb : Nat.ModEq N (d.val*towerCompanionSize N K d.val) 1 := by
    simpa using hd1.mul (towerCompanion_mod N K d.val).1
  exact P.layout_dimension_mod N hN d.property.2 hb (by change N∣0; simp)

def nextGradedDimension (N K : ℕ) (hN : 0< N) (hK : 0< K) (d : GradedDimension N) : GradedDimension N := by
  let D := (stageGeometry N K hN hK d).dimension N
  have hD : 0< D := by have := stageGeometry_grows N K hN hK d; omega
  refine ⟨D,hD,?_⟩
  have hmod := stageGeometry_dim_mod N K hN hK d
  by_cases h1 : N=1
  · simp [h1]
  · have hN1 : 1< N := by omega
    have hrem : D%N=1 := by
      change D%N=1%N at hmod
      rwa [Nat.mod_eq_of_lt hN1] at hmod
    have hdiv := Nat.mod_add_div D N
    rw [hrem] at hdiv
    refine ⟨D/N,?_⟩
    omega

/-- Factorials are a finite universal family for all powers required by
stage n. This schedule is known before any smallness budgets. -/
def stageK (n : ℕ) : ℕ := (n+1).factorial

theorem stageK_pos (n : ℕ) : 0< stageK n := Nat.factorial_pos _

def powerDimSeq (N : ℕ) (hN : 0< N) : ℕ→GradedDimension N
  | 0=>⟨1,by decide,by simp⟩
  | n+1=> nextGradedDimension N (stageK n) hN (stageK_pos n) (powerDimSeq N hN n)

def stepGeometry (N : ℕ) (hN : 0< N) (n : ℕ) :=
  stageGeometry N (stageK n) hN (stageK_pos n) (powerDimSeq N hN n)

def stepLeft (N : ℕ) (hN : 0< N) (n : ℕ) :
    Fin (powerDimSeq N hN n).val↪Fin (powerDimSeq N hN (n+1)).val :=
  (stepGeometry N hN n).oldEmbedding N hN

def stepRight (N : ℕ) (hN : 0< N) (n : ℕ) :
    Fin (powerDimSeq N hN n).val↪Fin (powerDimSeq N hN (n+1)).val :=
  plusCopy ((stepGeometry N hN n).newEmbedding N hN) (by
    have := (towerCompanion_large N (stageK n) (powerDimSeq N hN n).val hN (stageK_pos n)).1; omega)

theorem stepCopies_separate (N : ℕ) (hN : 0< N) (n : ℕ) (i j : Fin (powerDimSeq N hN n).val) :
    stepLeft N hN n i≠stepRight N hN n j :=
  (stepGeometry N hN n).embeddings_separate N hN i _

theorem stepLeft_grade (N : ℕ) (hN : 0< N) (n : ℕ) (i : Fin (powerDimSeq N hN n).val) :
    Nat.ModEq N (stepLeft N hN n i).val i.val := by rfl

theorem stepRight_grade (N : ℕ) (hN : 0< N) (n : ℕ) (i : Fin (powerDimSeq N hN n).val) :
    Nat.ModEq N (stepRight N hN n i).val i.val := by
  let P := stepGeometry N hN n
  let d := (powerDimSeq N hN n).val
  let m := towerCompanionSize N (stageK n) d
  have h0 := (P.offset_dvd N hN (powerDimSeq N hN n).property.2 (by change N∣0; simp)).modEq_zero_nat
  have h1 := ((towerCompanion_mod N (stageK n) d).1.mul_left i.val)
  change Nat.ModEq N (P.offset N+(firstCopy (m:=m) (by
    have := (towerCompanion_large N (stageK n) d hN (stageK_pos n)).1; omega) i).val) i.val
  rw [firstCopy_val]
  simpa using h0.add h1

/-- The prescribed two-copy embedding, with true/false corresponding to
the plus/minus halves of the same actual old cell. -/
def stepCopyEmbedding (N : ℕ) (hN : 0< N) (n : ℕ) :
    (Fin (powerDimSeq N hN n).val×Bool)↪Fin (powerDimSeq N hN (n+1)).val where
  toFun x:=if x.2 then stepRight N hN n x.1 else stepLeft N hN n x.1
  inj' := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    cases b <;> cases c
    · exact Prod.ext ((stepLeft N hN n).injective (by simpa using h)) rfl
    · exact False.elim (stepCopies_separate N hN n i j (by simpa using h))
    · exact False.elim (stepCopies_separate N hN n j i (by simpa using h.symm))
    · exact Prod.ext ((stepRight N hN n).injective (by simpa using h)) rfl

def powerExtra (N : ℕ) (hN : 0< N) (n : ℕ) : ℕ :=
  (powerDimSeq N hN (n+1)).val-2*(powerDimSeq N hN n).val

theorem powerExtra_pos (N : ℕ) (hN : 0< N) (n : ℕ) : 0< powerExtra N hN n := by
  have h := stageGeometry_grows N (stageK n) hN (stageK_pos n) (powerDimSeq N hN n)
  change 0<(stepGeometry N hN n).dimension N-2*(powerDimSeq N hN n).val
  exact Nat.sub_pos_of_lt h

/-- Complete the prescribed embeddings by enumerating the actual remaining
coordinates. The cardinality proof does not relabel either old copy. -/
def powerSlots (N : ℕ) (hN : 0< N) (n : ℕ) :
    ((Fin (powerDimSeq N hN n).val×Bool)⊕Fin (powerExtra N hN n))≃Fin (powerDimSeq N hN (n+1)).val := by
  let E := stepCopyEmbedding N hN n
  let e := completeEmbedding E
  have hc := Fintype.card_congr e
  have he : Fintype.card (Fin (powerExtra N hN n))=Fintype.card (Outside E) := by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at hc
    erw [Fintype.card_fin]
    unfold powerExtra
    omega
  exact (Equiv.sumCongr (Equiv.refl _) (Fintype.equivOfCardEq he)).trans e

@[simp] theorem powerSlots_left (N : ℕ) (hN : 0< N) (n : ℕ) (i : Fin (powerDimSeq N hN n).val) :
    powerSlots N hN n (Sum.inl (i,false))=stepLeft N hN n i := by
  rfl
@[simp] theorem powerSlots_right (N : ℕ) (hN : 0< N) (n : ℕ) (i : Fin (powerDimSeq N hN n).val) :
    powerSlots N hN n (Sum.inl (i,true))=stepRight N hN n i := by
  rfl

def powerCellLayout (N : ℕ) (hN : 0< N) : CellLayout where
  d := fun n=>(powerDimSeq N hN n).val
  extra := powerExtra N hN
  d_zero := rfl
  extra_pos := powerExtra_pos N hN
  slots := powerSlots N hN

/-- The actual raw duplication in the analytic tower is the sum of the
same two coordinate corners used by the finite matrix construction. -/
theorem rawAlpha_powerCorners (N : ℕ) (hN : 0< N) (n : ℕ) (t : RawMatrix (powerCellLayout N hN) n) :
    rawAlpha (powerCellLayout N hN) n t=
      paddedMatrix (stepLeft N hN n) t+paddedMatrix (stepRight N hN n) t := by
  let g := powerCellLayout N hN
  let e := stepLeft N hN n
  let f := stepRight N hN n
  have hsep : ∀ i j,e i≠f j := stepCopies_separate N hN n
  have hleft (i : Fin (g.d n)) : g.slots n (.inl (i,false))=e i := powerSlots_left N hN n i
  have hright (i : Fin (g.d n)) : g.slots n (.inl (i,true))=f i := powerSlots_right N hN n i
  have freshL (a : Fin (g.extra n)) : g.slots n (.inr a)∉Set.range e := by
    rintro ⟨i,hi⟩
    have := (g.slots n).injective ((hleft i).trans hi)
    cases this
  have freshR (a : Fin (g.extra n)) : g.slots n (.inr a)∉Set.range f := by
    rintro ⟨i,hi⟩
    have := (g.slots n).injective ((hright i).trans hi)
    cases this
  have noL (i : Fin (g.d n)) : f i∉Set.range e := fun ⟨j,h⟩=> hsep j i h
  have noR (i : Fin (g.d n)) : e i∉Set.range f := fun ⟨j,h⟩=> hsep i j h.symm
  ext a b
  obtain ⟨a,rfl⟩ := (g.slots n).surjective a
  obtain ⟨b,rfl⟩ := (g.slots n).surjective b
  change rawAlpha g n t (g.slots n a) (g.slots n b)=_
  rw [rawAlpha_slots]
  change _ = paddedMatrix e t (g.slots n a) (g.slots n b) + paddedMatrix f t (g.slots n a) (g.slots n b)
  rcases a with ⟨i,a⟩|a <;> rcases b with ⟨j,b⟩|b
  · cases a <;> cases b
    · simp [duplicateMatrix,hleft,paddedMatrix_row_zero f t (e i) (noR i)]
      exact (paddedMatrix_apply e t i j).symm
    · simp [duplicateMatrix,hleft,hright,paddedMatrix_col_zero e t (f j) (noL j),paddedMatrix_row_zero f t (e i) (noR i)]
    · simp [duplicateMatrix,hleft,hright,paddedMatrix_col_zero f t (e j) (noR j),paddedMatrix_row_zero e t (f i) (noL i)]
    · simp [duplicateMatrix,hright,paddedMatrix_row_zero e t (f i) (noL i)]
      exact (paddedMatrix_apply f t i j).symm
  · erw [paddedMatrix_col_zero e t _ (freshL b),paddedMatrix_col_zero f t _ (freshR b),zero_add]
    rfl
  · erw [paddedMatrix_row_zero e t _ (freshL a),paddedMatrix_row_zero f t _ (freshR a),zero_add]
    rfl
  · erw [paddedMatrix_row_zero e t _ (freshL a),paddedMatrix_row_zero f t _ (freshR a),zero_add]
    rfl

/-- A strictly positive finite lower bound for all cell weights. This
bound is picked at the already fixed stage, not uniformly in n. -/
theorem cellWeight_positive_floor (g : CellLayout) (n : ℕ) (hd : 0< g.d n) :
    ∃ ω : ℝ,0<ω ∧ ∀ i,ω≤ cellWeight g n i := by
  classical
  let s := (Finset.univ : Finset (Fin (g.d n))).image (cellWeight g n)
  have hne : s.Nonempty := ⟨cellWeight g n ⟨0,hd⟩,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
  let ω := s.min' hne
  have hmem : ω∈s := Finset.min'_mem s hne
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hmem
  refine ⟨ω,by rw [←hi]; exact cellWeight_pos g n i,?_⟩
  intro j
  exact Finset.min'_le s _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: PowerTowerStep.lean -/

/-! Specialize the finite power construction to the actual Lebesgue cell
schedule and remove the artificial finite-coefficient representation from
its interface. The power orbit is an ordinary polynomial orbit, as proved
by reindexing the allowed degrees. New proof-body source, uncompiled. -/
noncomputable section
open Polynomial
open scoped Matrix BigOperators ComplexOrder
namespace PositiveInvariantSubspace.LJW

section Representation
variable {d : ℕ}

/-- Truncation is exact on a nilpotent old matrix, even for a polynomial
of arbitrarily large degree. -/
theorem arrayEval_trunc (t : SquareMatrix d) (ht : t^d=0) (p : ℂ[X]) :
    arrayEval t (fun j=> p.coeff j.val)=aeval t p := by
  classical
  rw [arrayEval,Fin.sum_univ_eq_sum_range (fun n=> p.coeff n • t^n),matrix_aeval_support]
  let s := Finset.range d ∪ p.support
  have h1 : (∑ j ∈ Finset.range d,p.coeff j • t^j)=∑ j ∈ s,p.coeff j • t^j := by
    apply Finset.sum_subset (Finset.subset_union_left)
    intro j _ hj
    have hd : d≤ j := by simpa only [Finset.mem_range,not_lt] using hj
    rw [pow_eq_zero_of_le hd ht,smul_zero]
  have h2 : (∑ j ∈ p.support,p.coeff j • t^j)=∑ j ∈ s,p.coeff j • t^j := by
    apply Finset.sum_subset (Finset.subset_union_right)
    intro j _ hj
    have hz : p.coeff j=0 := by by_contra h; exact hj (mem_support_iff.mpr h)
    rw [hz,zero_smul]
  exact h1.trans h2.symm

theorem PowerSupported.toArray {k : ℕ} {p : ℂ[X]} (hp : PowerSupported k p) :
    PowerArray (d:=d) k (fun j=> p.coeff j.val) := by
  intro j hj
  exact goodDegrees_spec.mpr (hp j.val hj)

/-- Explicitly supported polynomials give elements of the ideal in the
ordinary power algebra. No definition of invariant ideal is involved. -/
theorem powerSupported_eval {A : Type*} [Ring A] [Algebra ℂ A]
    (T : A) (k : ℕ) (hk : 0< k) (p : ℂ[X]) (hp : PowerSupported k p) :
    ∃ q : ℂ[X], (∀ j,q.coeff j≠0→2≤ j) ∧ aeval (T^k) q=aeval T p := by
  classical
  let q := ∑ n ∈ p.support,C (p.coeff n)*X^(n/k)
  refine ⟨q,?_,?_⟩
  · intro j hj
    by_contra! hn
    apply hj
    dsimp [q]
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro n hnS
    have hdeg := hp n (mem_support_iff.mp hnS)
    have hdiv : 2≤ n/k := (Nat.le_div_iff_mul_le hk).mpr (by simpa [Nat.mul_comm] using hdeg.1)
    have hne : n/k≠j := by omega
    simp [coeff_C_mul_X_pow,hne,hne.symm]
  · calc
      aeval (T^k) q = ∑ n ∈ p.support, (algebraMap ℂ A (p.coeff n)) * (T^k)^(n/k) := by
        simp only [q,map_sum,map_mul,map_pow,aeval_C,aeval_X]
      _ = ∑ n ∈ p.support, (algebraMap ℂ A (p.coeff n)) * T^n := by
        apply Finset.sum_congr rfl
        intro n hnS
        have hdiv := (hp n (mem_support_iff.mp hnS)).2
        rw [←pow_mul,Nat.mul_comm k (n/k),Nat.div_mul_cancel hdiv]
      _ = aeval T (∑ n ∈ p.support,C (p.coeff n)*X^n) := by
        simp only [map_sum,map_mul,map_pow,aeval_C,aeval_X]
      _ = aeval T p := congrArg (aeval T) p.as_sum_support_C_mul_X_pow.symm

end Representation

/-- Norm-one ball of the required finite power ideal. -/
def RawPowerBall {d : ℕ} (w : Fin d→ℝ) (t : SquareMatrix d) (k : ℕ) (A : SquareMatrix d) : Prop :=
  EndpointBound w A 1 ∧ ∃ p : ℂ[X],PowerSupported k p ∧ A=aeval t p

/-- The finite step on the precise cell geometry used by `rawLift`.
All matrix comparisons are with actual replication `rawAlpha`. The
arbitrary future δ and γ are picked after the cell layout is fixed.
This theorem supplies both power Split and full-space power Reach. -/
theorem actual_cell_power_step (N : ℕ) (hN : 0< N) (n : ℕ)
    (t : RawMatrix (powerCellLayout N hN) n)
    (ht : LowerWidth t 1) (gt : GradedWidth t N 1)
    (pt : ∀ i j,0≤ t i j) (st : ∀ i j : Fin ((powerCellLayout N hN).d n),i.val=j.val+1→0< t i j)
    (M δ γ a c V W : ℝ) (hM : M<1) (htM : EndpointBound (cellWeight (powerCellLayout N hN) n) t M)
    (hδ : 0<δ) (hγ : 0<γ) (ha : 0< a) (hc : 0< c) (hV : 0≤ V) (hW : 0≤ W) :
    let g := powerCellLayout N hN
    let e := stepLeft N hN n
    let f := stepRight N hN n
    let w := cellWeight g (n+1)
    ∃ (S : RawMatrix g (n+1)) (M' μ : ℝ),M'<1 ∧ 0<μ ∧
      EndpointBound w S M' ∧ EndpointBound w (S-rawAlpha g n t) δ ∧
      (∀ i j,rawAlpha g n t i j≤ S i j) ∧ (∀ i j,0≤ S i j) ∧
      LowerWidth S 1 ∧ GradedWidth S N 1 ∧
      (∀ i j : Fin (g.d (n+1)),i.val=j.val+1→0< S i j) ∧ S^(g.d (n+1))=0 ∧
      (∀ k v u,CopyPowerTest (K:=stageK n) N e f w a c V W k v u→
        ∃ A : RawMatrix g (n+1),RawPowerBall w S k A ∧ μ≤(rawPair w (A *ᵥ v) u).re) ∧
      (∀ k,0< k→k∣stageK n→∀ A B : RawMatrix g n,
        RawPowerBall (cellWeight g n) t k A→RawPowerBall (cellWeight g n) t k B→
        ∃ C : RawMatrix g (n+1),RawPowerBall w S k C ∧
          EndpointBound w (C-(show RawMatrix g (n+1) from paddedMatrix e A+paddedMatrix f B)) γ) := by
  dsimp only
  let g := powerCellLayout N hN
  let d := (powerDimSeq N hN n).val
  let K := stageK n
  let m := towerCompanionSize N K d
  let e := stepLeft N hN n
  let f := stepRight N hN n
  let w := cellWeight g (n+1)
  have hd := (powerDimSeq N hN n).property.1
  have hdN := (powerDimSeq N hN n).property.2
  have hK := stageK_pos n
  obtain ⟨hm,hdm⟩ := towerCompanion_large N K d hN hK
  obtain ⟨hmN,hmK⟩ := towerCompanion_mod N K d
  obtain ⟨ω,hω,hw⟩ := cellWeight_positive_floor g (n+1) (powerDimSeq N hN (n+1)).property.1
  have hwL (i : Fin d) : w (e i)=cellWeight g n i/2 := by
    rw [←powerSlots_left N hN n i]
    exact cellWeight_old g n i false
  have hwR (i : Fin d) : w (f i)=cellWeight g n i/2 := by
    rw [←powerSlots_right N hN n i]
    exact cellWeight_old g n i true
  obtain ⟨S,M',μ,hM',hμ,hS,hSX,hDom,hpos,hL,hG,hSub,hnil,hReach,hSplit⟩ :=
    actual_power_step hd hm hdm hN hK hdN hmN hmK t ht gt pt st (cellWeight g n)
      M δ γ a c V W hM htM hδ hγ ha hc hV hW w ω hω hw hwL hwR
  have hbase : twoCopyBase e ((stepGeometry N hN n).newEmbedding N hN) (show 0< m by omega) t=rawAlpha g n t :=
    (rawAlpha_powerCorners N hN n t).symm
  -- `twoCopyBase` takes the actual larger new embedding, not `stepRight`.
  -- The equality above unfolds `stepRight` as its first companion copy.
  erw [hbase] at hSX hDom
  refine ⟨S,M',μ,hM',hμ,hS,hSX,hDom,hpos,hL,hG,hSub,hnil,?_,?_⟩
  · intro k v u htest
    obtain ⟨j,z,hj,hl,hz,hb,hp⟩ := hReach k v u htest
    refine ⟨z • S^j.val,⟨hb,C z*X^j.val,?_,?_⟩,hp⟩
    · exact powerSupported_C_mul z _ (powerSupported_X_pow k j.val ⟨hl,hj⟩)
    · erw [map_mul, map_pow, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, one_mul]
      rfl
  · intro k hk hkK A B hA hB
    obtain ⟨hAb,p,hps,hp⟩ := hA
    obtain ⟨hBb,q,hqs,hq⟩ := hB
    let x : Fin d→ℂ := fun j=> p.coeff j.val
    let y : Fin d→ℂ := fun j=> q.coeff j.val
    have hx : arrayEval t x=A := (arrayEval_trunc t (rawLower_nilpotent t ht) p).trans hp.symm
    have hy : arrayEval t y=B := (arrayEval_trunc t (rawLower_nilpotent t ht) q).trans hq.symm
    obtain ⟨r,hrs,hrb,herr⟩ := hSplit k hk hkK x y hps.toArray hqs.toArray
      (by erw [hx]; exact hAb) (by erw [hy]; exact hBb)
    erw [hx,hy] at herr
    exact ⟨aeval S r,⟨hrb,r,hrs,rfl⟩,herr⟩

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: PowerTowerRecursion.lean -/

/-! Concrete recursive choice of the graded power tower. No existence of a
sequence of compatible matrices is an input to this file. Each successor
is obtained from `actual_cell_power_step` on its prescribed cell geometry.
The finite matrix theorem and these new proof scripts are uncompiled. -/
noncomputable section
open Polynomial Filter
open scoped Matrix BigOperators ComplexOrder Topology
namespace PositiveInvariantSubspace.LJW

/-- The degree-truncated representative of an element of a finite power ball.
A coefficient at a forbidden degree is zero even after truncation. -/
def rawPowerRep (d : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ j : Fin d, C (p.coeff j.val)*X^j.val

theorem rawPowerRep_coeff (d : ℕ) (p : ℂ[X]) (j : ℕ) :
    (rawPowerRep d p).coeff j = if j< d then p.coeff j else 0 := by
  classical
  rw [rawPowerRep,finsetSum_coeff]
  by_cases hj : j< d
  · rw [if_pos hj, Finset.sum_eq_single (⟨j,hj⟩ : Fin d)]
    · simp [coeff_C_mul_X_pow]
    · intro i _ hi
      have hn : i.val≠j := fun h=> hi (Fin.ext h)
      simp [coeff_C_mul_X_pow,hn,hn.symm]
    · simp
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i _
    have hn : i.val≠j := by omega
    simp [coeff_C_mul_X_pow,hn,hn.symm]

theorem rawPowerRep_supported {k : ℕ} {p : ℂ[X]} (hp : PowerSupported k p) (d : ℕ) :
    PowerSupported k (rawPowerRep d p) := by
  intro j hj
  rw [rawPowerRep_coeff] at hj
  by_cases h : j< d
  · exact hp j (by simpa [h] using hj)
  · simp [h] at hj

theorem rawPowerRep_eval {d : ℕ} (t : SquareMatrix d) (ht : t^d=0) (p : ℂ[X]) :
    aeval t (rawPowerRep d p)=aeval t p := by
  rw [←arrayEval_trunc t ht p]
  simp [rawPowerRep,arrayEval,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul]

theorem rawPowerRep_cost_le (d : ℕ) (p : ℂ[X]) :
    rawPolyCost (rawPowerRep d p) ≤ (d:ℝ)*coeffL1 (fun i : Fin d=> p.coeff i.val) := by
  classical
  have hsub : (rawPowerRep d p).support ⊆ Finset.range d := by
    intro i hi
    have hn := mem_support_iff.mp hi
    rw [rawPowerRep_coeff] at hn
    exact Finset.mem_range.mpr (by by_contra h; simp [h] at hn)
  unfold rawPolyCost
  calc
    _ ≤ ∑ i ∈ Finset.range d, (i:ℝ)*‖(rawPowerRep d p).coeff i‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _=> by positivity)
    _ ≤ ∑ i ∈ Finset.range d, (d:ℝ)*‖p.coeff i‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [rawPowerRep_coeff,if_pos (Finset.mem_range.mp hi)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hi).le) (norm_nonneg _)
    _ = _ := by rw [←Finset.mul_sum,coeffL1,Fin.sum_univ_eq_sum_range (fun i => ‖p.coeff i‖)]

/-- A stage's finite coefficient bound is a property of its actual matrix,
not an extra assumption imposed on later polynomials. -/
theorem rawPowerRep_uniform {d : ℕ} (hd : 0< d) (w : Fin d→ℝ) (t : SquareMatrix d)
    (hl : LowerWidth t 1) (hs : ∀ i j : Fin d,i.val=j.val+1→0< t i j) :
    ∃ C : ℝ, 0< C ∧ ∀ k A, RawPowerBall w t k A→
      ∃ p : ℂ[X], PowerSupported k p ∧ aeval t p=A ∧ rawPolyCost p≤ C := by
  obtain ⟨C,hC,hbound⟩ := arrayEval_coeff_uniform t hd hl (fun i j h=>(hs i j h).ne')
  refine ⟨1+(d:ℝ)*C,by positivity,?_⟩
  intro k A hA
  obtain ⟨hb,p,hps,hp⟩ := hA
  let q := rawPowerRep d p
  have he : arrayEval t (fun i=> p.coeff i.val)=A :=
    (arrayEval_trunc t (rawLower_nilpotent t hl) p).trans hp.symm
  have hm := hbound w (fun i=> p.coeff i.val) (by rw [he]; exact hb)
  refine ⟨q,rawPowerRep_supported hps d,(rawPowerRep_eval t (rawLower_nilpotent t hl) p).trans hp.symm,?_⟩
  calc
    rawPolyCost q ≤ (d:ℝ)*coeffL1 (fun i : Fin d=> p.coeff i.val) := rawPowerRep_cost_le d p
    _ ≤ (d:ℝ)*C := mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ _ := by linarith

variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN

/-- Stage n contains a concrete matrix, its strict endpoint bound, a certified
coefficient budget, and the minimum of the already produced Reach margins.
The latter is an accumulator, so choices at n never depend on future n. -/
structure PowerNode (n : ℕ) where
  t : RawMatrix g n
  M : ℝ
  delta : ℝ
  mu : ℝ
  margin : ℝ
  cost : ℝ
  strict : M<1
  bound : EndpointBound (cellWeight g n) t M
  lower : LowerWidth t 1
  graded : GradedWidth t N 1
  positive : ∀ i j,0≤ t i j
  subdiag : ∀ i j : Fin ((g).d n),i.val=j.val+1→0< t i j
  delta_pos : 0< delta
  mu_pos : 0< mu
  margin_pos : 0< margin
  margin_le_mu : margin≤ mu
  cost_pos : 0< cost
  rep : ∀ k A,RawPowerBall (cellWeight g n) t k A→
    ∃ p : ℂ[X],PowerSupported k p ∧ aeval t p=A ∧ rawPolyCost p≤ cost

private theorem powerNode_make {n : ℕ} (t : RawMatrix g n)
    (M δ μ r : ℝ) (hM : M<1) (hb : EndpointBound (cellWeight g n) t M)
    (hl : LowerWidth t 1) (hg : GradedWidth t N 1) (hp : ∀ i j,0≤ t i j)
    (hs : ∀ i j : Fin ((g).d n),i.val=j.val+1→0< t i j)
    (hδ : 0<δ) (hμ : 0<μ) (hr : 0< r) (hrμ : r≤μ) :
    ∃ a : PowerNode N hN n, a.t=t ∧ a.M=M ∧ a.delta=δ ∧ a.mu=μ ∧ a.margin=r := by
  obtain ⟨C,hC,hrep⟩ := rawPowerRep_uniform (powerDimSeq N hN n).property.1
    (cellWeight g n) t hl hs
  exact ⟨⟨t,M,δ,μ,r,C,hM,hb,hl,hg,hp,hs,hδ,hμ,hr,hrμ,hC,hrep⟩,rfl,rfl,rfl,rfl,rfl⟩

/-- The initial actual 1 by 1 zero matrix and its budgets. -/
theorem powerFirst_exists : ∃ a : PowerNode N hN 0,
    a.t=0 ∧ a.delta=1/2 ∧ a.mu=1 ∧ a.margin=1 := by
  let t : RawMatrix g 0 := 0
  have hl : LowerWidth t 1 := fun _ _ _=> rfl
  have hs : ∀ i j : Fin ((g).d 0),i.val=j.val+1→0< t i j := by
    intro i j hij
    have hi := i.isLt
    change i.val < 1 at hi
    omega
  obtain ⟨a,ht,_,hd,hm,hr⟩ := powerNode_make N hN t 0 (1/2) 1 1 zero_lt_one
    (endpoint_zero _ 0 le_rfl (fun i=>(cellWeight_pos g 0 i).le)) hl
    (fun i j h=> False.elim (h rfl)) (fun _ _=> le_rfl) hs
    (by norm_num) zero_lt_one zero_lt_one le_rfl
  exact ⟨a,ht,hd,hm,hr⟩

/-- At successor step the positive separation margin already known at every
past level controls the patch error; the old matrix's coefficient bound
controls its eventual polynomial evaluation. -/
def nodeGamma {n : ℕ} (a : PowerNode N hN n) : ℝ := dyadic (n+4)*a.margin

def nodeDelta {n : ℕ} (a : PowerNode N hN n) : ℝ :=
  min (a.delta/2) (min (nodeGamma N hN a/(2*a.cost))
    (dyadic ((n+1)*(g).d n)/(2*((g).d n:ℝ))))

theorem nodeGamma_pos {n : ℕ} (a : PowerNode N hN n) : 0< nodeGamma N hN a := by
  unfold nodeGamma dyadic
  exact mul_pos (by positivity) a.margin_pos

theorem nodeDelta_spec {n : ℕ} (a : PowerNode N hN n) :
    0< nodeDelta N hN a ∧ nodeDelta N hN a≤ a.delta/2 ∧
    2*a.cost*nodeDelta N hN a≤ nodeGamma N hN a ∧
    2*((g).d n:ℝ)*nodeDelta N hN a≤ dyadic ((n+1)*(g).d n) := by
  have hd : 0<((g).d n:ℝ) := by exact_mod_cast (powerDimSeq N hN n).property.1
  have hc := a.cost_pos
  have hδ := a.delta_pos
  have hg := nodeGamma_pos N hN a
  have hdy : 0< dyadic ((n+1)*(g).d n) := by unfold dyadic; positivity
  unfold nodeDelta
  refine ⟨lt_min (half_pos hδ) (lt_min (div_pos hg (by positivity)) (div_pos hdy (by positivity))),
    min_le_left _ _,?_,?_⟩
  · have hh := (min_le_right (a.delta/2) _).trans
      (min_le_left (nodeGamma N hN a/(2*a.cost)) (dyadic ((n+1)*(g).d n)/(2*((g).d n:ℝ))))
    have h := (le_div_iff₀ (show 0<2*a.cost by positivity)).mp hh
    linarith only [h,show 2*a.cost*min (a.delta/2) (min (nodeGamma N hN a/(2*a.cost)) (dyadic ((n+1)*(g).d n)/(2*((g).d n:ℝ)))) =
      min (a.delta/2) (min (nodeGamma N hN a/(2*a.cost)) (dyadic ((n+1)*(g).d n)/(2*((g).d n:ℝ))))*(2*a.cost) by ring]
  · have hh := (min_le_right (a.delta/2) _).trans
      (min_le_right (nodeGamma N hN a/(2*a.cost)) (dyadic ((n+1)*(g).d n)/(2*((g).d n:ℝ))))
    have h := (le_div_iff₀ (show 0<2*((g).d n:ℝ) by positivity)).mp hh
    linarith only [h,show 2*((g).d n:ℝ)*min (a.delta/2) (min (nodeGamma N hN a/(2*a.cost)) (dyadic ((n+1)*(g).d n)/(2*((g).d n:ℝ)))) =
      min (a.delta/2) (min (nodeGamma N hN a/(2*a.cost)) (dyadic ((n+1)*(g).d n)/(2*((g).d n:ℝ))))*(2*((g).d n:ℝ)) by ring]

/-- Expanding finite test classes. Fixed thresholds 1/4 and 2 suffice
for normalized compatible L¹ pairs, but not for the direct arbitrary dual
functional proof. The geometry does not depend on these thresholds. -/
def nodeTestLower (n : ℕ) : ℝ := 1/((n:ℝ)+4)
def nodeTestUpper (n : ℕ) : ℝ := (n:ℝ)+2

theorem nodeTestLower_pos (n : ℕ) : 0< nodeTestLower n := by unfold nodeTestLower; positivity

theorem nodeTestUpper_nonneg (n : ℕ) : 0≤ nodeTestUpper n := by unfold nodeTestUpper; positivity

/-- Exact one-step invariant, with no assumption of transitivity at the limit.
The split/reach conclusions are the actual finite matrix conclusions. -/
structure NodeFollows {n : ℕ} (a : PowerNode N hN n) (b : PowerNode N hN (n+1)) : Prop where
  delta_eq : b.delta=nodeDelta N hN a
  margin_eq : b.margin=min b.mu a.margin
  close : EndpointBound (cellWeight g (n+1)) (b.t-rawAlpha g n a.t) b.delta
  dominate : ∀ i j,rawAlpha g n a.t i j≤ b.t i j
  reach : ∀ k v u,CopyPowerTest (K:=stageK n) N (stepLeft N hN n) (stepRight N hN n)
      (cellWeight g (n+1)) (nodeTestLower n) (nodeTestLower n) (nodeTestUpper n) (nodeTestUpper n) k v u→
      ∃ A : RawMatrix g (n+1),RawPowerBall (cellWeight g (n+1)) b.t k A ∧
        b.mu≤(rawPair (cellWeight g (n+1)) (A *ᵥ v) u).re
  split : ∀ k,0< k→k∣stageK n→∀ A B : RawMatrix g n,
    RawPowerBall (cellWeight g n) a.t k A→RawPowerBall (cellWeight g n) a.t k B→
    ∃ C : RawMatrix g (n+1),RawPowerBall (cellWeight g (n+1)) b.t k C ∧
      EndpointBound (cellWeight g (n+1))
        (C-(show RawMatrix g (n+1) from paddedMatrix (stepLeft N hN n) A+paddedMatrix (stepRight N hN n) B))
        (nodeGamma N hN a)

/-- Apply the already written finite constructor at the chosen numerical
budgets. This is the concrete dependent choice step of the existence proof. -/
theorem nodeSuccessor_exists {n : ℕ} (a : PowerNode N hN n) :
    ∃ b : PowerNode N hN (n+1), NodeFollows N hN a b := by
  obtain ⟨S,M,μ,hM,hμ,hS,hclose,hdom,hpos,hl,hg,hs,_,hReach,hSplit⟩ :=
    actual_cell_power_step N hN n a.t a.lower a.graded a.positive a.subdiag
      a.M (nodeDelta N hN a) (nodeGamma N hN a) (nodeTestLower n) (nodeTestLower n) (nodeTestUpper n) (nodeTestUpper n) a.strict a.bound
      (nodeDelta_spec N hN a).1 (nodeGamma_pos N hN a) (nodeTestLower_pos n) (nodeTestLower_pos n)
      (nodeTestUpper_nonneg n) (nodeTestUpper_nonneg n)
  obtain ⟨b,ht,_,hδ,hm,hr⟩ := powerNode_make N hN S M (nodeDelta N hN a) μ (min μ a.margin)
    hM hS hl hg hpos hs (nodeDelta_spec N hN a).1 hμ (lt_min hμ a.margin_pos) (min_le_left _ _)
  refine ⟨b,⟨hδ,by rw [hr,hm],?_,?_,?_,?_⟩⟩
  · rwa [ht,hδ]
  · rwa [ht]
  · rwa [ht,hm]
  · rwa [ht]

/-- One actual infinite sequence of finite matrices, independent of p. -/
def powerNodes : (n : ℕ) → PowerNode N hN n
  | 0 => (powerFirst_exists N hN).choose
  | n+1 => (nodeSuccessor_exists N hN (powerNodes n)).choose

theorem powerNodes_initial : (powerNodes N hN 0).t=0 ∧
    (powerNodes N hN 0).delta=1/2 ∧ (powerNodes N hN 0).mu=1 ∧
    (powerNodes N hN 0).margin=1 := (powerFirst_exists N hN).choose_spec

theorem powerNodes_follows (n : ℕ) : NodeFollows N hN (powerNodes N hN n) (powerNodes N hN (n+1)) :=
  (nodeSuccessor_exists N hN (powerNodes N hN n)).choose_spec

theorem powerNodes_budget (n : ℕ) :
    (powerNodes N hN (n+1)).delta≤(powerNodes N hN n).delta/2 ∧
    2*(powerNodes N hN n).cost*(powerNodes N hN (n+1)).delta≤ nodeGamma N hN (powerNodes N hN n) ∧
    2*((g).d n:ℝ)*(powerNodes N hN (n+1)).delta≤ dyadic ((n+1)*(g).d n) := by
  rw [(powerNodes_follows N hN n).delta_eq]
  exact (nodeDelta_spec N hN _).2

theorem powerNodes_margin_le {n l : ℕ} (h : n≤ l) :
    (powerNodes N hN l).margin≤(powerNodes N hN n).mu := by
  have hm : Antitone (fun j=>(powerNodes N hN j).margin) :=
    antitone_nat_of_succ_le (fun j=> by rw [(powerNodes_follows N hN j).margin_eq]; exact min_le_right _ _)
  exact (hm h).trans (powerNodes N hN n).margin_le_mu

theorem powerNodes_delta_decay (n k : ℕ) :
    (powerNodes N hN (n+k)).delta≤(powerNodes N hN n).delta*dyadic k := by
  induction k with
  | zero=> simp [dyadic]
  | succ k ih=>
    calc
      _ ≤ (powerNodes N hN (n+k)).delta/2 := powerNodes_budget N hN (n+k) |>.1
      _ ≤ ((powerNodes N hN n).delta*dyadic k)/2 := by linarith
      _ = _ := by simp [dyadic,pow_succ]; ring

/-- The fixed-margin tail estimate. The early margin remains fixed as the
number of descendant copies tends to infinity. -/
theorem powerNodes_split_tail (n h : ℕ) :
    (∑ j ∈ Finset.range h,nodeGamma N hN (powerNodes N hN (n+j))) ≤
      (powerNodes N hN n).mu * (2*dyadic (n+4)) := by
  have hmu := (powerNodes N hN n).mu_pos.le
  have hsum (r : ℕ) : (∑ j ∈ Finset.range r,dyadic j)≤2 := by
    have he (k : ℕ) : (∑ j ∈ Finset.range k,dyadic j)+2*dyadic k=2 := by
      induction k with
      | zero=> norm_num [dyadic]
      | succ k ih=> rw [Finset.sum_range_succ,show dyadic (k+1)=dyadic k/2 by simp [dyadic,pow_succ]; ring]; linarith
    have hn : 0≤ dyadic r := by unfold dyadic; positivity
    linarith [he r]
  calc
    _ ≤ ∑ j ∈ Finset.range h,(powerNodes N hN n).mu* (dyadic (n+4)*dyadic j) := by
      apply Finset.sum_le_sum
      intro j _
      have hmargin := powerNodes_margin_le N hN (show n≤ n+j by omega)
      have hdy : 0≤ dyadic (n+j+4) := by unfold dyadic; positivity
      have hh := mul_le_mul_of_nonneg_left hmargin hdy
      rw [show dyadic (n+j+4)=dyadic (n+4)*dyadic j by rw [show n+j+4=n+4+j by omega]; simp [dyadic,pow_add]] at hh
      unfold nodeGamma
      rw [show dyadic (n+j+4)=dyadic (n+4)*dyadic j by rw [show n+j+4=n+4+j by omega]; simp [dyadic,pow_add]]
      simpa [mul_comm,mul_left_comm,mul_assoc] using hh
    _ = (powerNodes N hN n).mu*dyadic (n+4)*(∑ j ∈ Finset.range h,dyadic j) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ _ := by
      have hdy : 0≤ dyadic (n+4) := by unfold dyadic; positivity
      have hh := mul_le_mul_of_nonneg_left (hsum h) (mul_nonneg hmu hdy)
      linarith only [hh,show (powerNodes N hN n).mu*dyadic (n+4)*2=(powerNodes N hN n).mu*(2*dyadic (n+4)) by ring]

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalJetAlgebra.lean -/

/-! Formal coordinate construction by finite polynomial coefficient correction.
All congruences are modulo X^D, not analytic identities. The recurrence uses
only division by the nonzero integer k. No topology on the full space of
formal series is needed. Source draft; not yet kernel checked. -/
noncomputable section
open Polynomial
open scoped BigOperators
namespace PositiveInvariantSubspace.LJW

abbrev JetPoly := ℂ[X]

def JetEq (D : ℕ) (f g : JetPoly) : Prop := X^D ∣ f-g

theorem jetEq_iff (D : ℕ) (f g : JetPoly) :
    JetEq D f g ↔ ∀ i< D, f.coeff i=g.coeff i := by
  unfold JetEq
  rw [Polynomial.X_pow_dvd_iff]
  simp only [coeff_sub, sub_eq_zero]

theorem jetEq_refl (D : ℕ) (f : JetPoly) : JetEq D f f := by
  exact (jetEq_iff D f f).mpr (fun _ _=> rfl)

theorem JetEq.symm {D : ℕ} {f g : JetPoly} (h : JetEq D f g) : JetEq D g f :=
  (jetEq_iff D g f).mpr (fun i hi=>((jetEq_iff D f g).mp h i hi).symm)

theorem JetEq.trans {D : ℕ} {f g h : JetPoly} (e : JetEq D f g) (e' : JetEq D g h) :
    JetEq D f h := (jetEq_iff D f h).mpr (fun i hi=>
      ((jetEq_iff D f g).mp e i hi).trans ((jetEq_iff D g h).mp e' i hi))

theorem JetEq.weaken {D E : ℕ} {f g : JetPoly} (h : JetEq D f g) (hED : E≤ D) : JetEq E f g :=
  (jetEq_iff E f g).mpr (fun i hi=>(jetEq_iff D f g).mp h i (hi.trans_le hED))

theorem JetEq.add {D : ℕ} {f g p q : JetPoly} (h : JetEq D f g) (h' : JetEq D p q) :
    JetEq D (f+p) (g+q) := by
  apply (jetEq_iff _ _ _).mpr
  intro i hi
  simp only [coeff_add]
  rw [(jetEq_iff _ _ _).mp h i hi,(jetEq_iff _ _ _).mp h' i hi]

theorem JetEq.sub {D : ℕ} {f g p q : JetPoly} (h : JetEq D f g) (h' : JetEq D p q) :
    JetEq D (f-p) (g-q) := by
  apply (jetEq_iff _ _ _).mpr
  intro i hi
  simp only [coeff_sub]
  rw [(jetEq_iff _ _ _).mp h i hi,(jetEq_iff _ _ _).mp h' i hi]

theorem JetEq.mul {D : ℕ} {f g p q : JetPoly} (h : JetEq D f g) (h' : JetEq D p q) :
    JetEq D (f*p) (g*q) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  refine ⟨u*p+g*v,?_⟩
  calc
    f*p-g*q=(f-g)*p+g*(p-q) := by ring
    _=X^D*(u*p+g*v) := by rw [hu,hv]; ring

theorem JetEq.pow {D : ℕ} {f g : JetPoly} (h : JetEq D f g) (k : ℕ) : JetEq D (f^k) (g^k) := by
  induction k with
  | zero => simpa using jetEq_refl D (1:JetPoly)
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem jetEq_mono_shift (D j : ℕ) (z : ℂ) (h : D≤ j) : JetEq D (C z*X^j) 0 := by
  refine (jetEq_iff _ _ _).mpr ?_
  intro i hi
  have : i≠j := by omega
  simp [coeff_C_mul_X_pow,this]

theorem jetEq_truncate (D : ℕ) (f : JetPoly) : JetEq D (rawPowerRep D f) f := by
  exact (jetEq_iff _ _ _).mpr (fun i hi=> by rw [rawPowerRep_coeff,if_pos hi])

theorem JetEq.eval {A : Type*} [Ring A] [Algebra ℂ A]
    {D : ℕ} {f g : JetPoly} (h : JetEq D f g) (a : A) (ha : a^D=0) :
    aeval a f=aeval a g := by
  obtain ⟨p,hp⟩ := h
  have he := congrArg (aeval a) hp
  simpa only [map_sub,map_mul,map_pow,aeval_X,ha,zero_mul,sub_eq_zero] using he

/-- Moving an X-divisible argument into a polynomial preserves jet congruences. -/
theorem JetEq.comp_outer {D : ℕ} {f g c : JetPoly} (h : JetEq D f g)
    (hc : c.coeff 0=0) : JetEq D (f.comp c) (g.comp c) := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := Polynomial.X_dvd_iff.mpr hc
  refine ⟨v^D*u.comp c,?_⟩
  have he := congrArg (fun p : JetPoly=> p.comp c) hu
  simp only [sub_comp,mul_comp,pow_comp,X_comp] at he
  rw [he,hv,mul_pow,mul_assoc]

/-- Substituting congruent arguments preserves congruences for every polynomial. -/
theorem JetEq.comp_inner {D : ℕ} (p : JetPoly) {f g : JetPoly} (h : JetEq D f g) :
    JetEq D (p.comp f) (p.comp g) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [add_comp] using hp.add hq
  | monomial i a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [mul_comp,C_comp,pow_comp,X_comp]
    exact (jetEq_refl D (C a)).mul (h.pow i)

theorem JetEq.comp {D : ℕ} {p q f g : JetPoly} (hp : JetEq D p q)
    (hf : JetEq D f g) (hc : f.coeff 0=0) : JetEq D (p.comp f) (q.comp g) :=
  (hp.comp_outer hc).trans (hf.comp_inner q)

/-- Coefficient n is the only extra condition when going from n to n+1. -/
theorem jetEq_succ {n : ℕ} {p q : JetPoly} (h : JetEq n p q)
    (hn : p.coeff n=q.coeff n) : JetEq (n+1) p q := by
  apply (jetEq_iff _ _ _).mpr
  intro i hi
  by_cases he : i=n
  · simpa only [he] using hn
  · exact (jetEq_iff _ _ _).mp h i (by omega)

/-- The first-order increment is unchanged by a multiplier of constant term 1. -/
theorem monomial_mul_unit_jet (n : ℕ) (z : ℂ) (v : JetPoly) (hv : v.coeff 0=1) :
    JetEq (n+1) ((C z*X^n)*v) (C z*X^n) := by
  have hv0 : X ∣ v-1 := Polynomial.X_dvd_iff.mpr (by simp [hv])
  obtain ⟨w,hw⟩ := hv0
  refine ⟨C z*w,?_⟩
  calc
    (C z*X^n)*v-C z*X^n=(C z*X^n)*(v-1) := by ring
    _=X^(n+1)*(C z*w) := by rw [hw,pow_succ]; ring

/-- A monomial of order n≥1 has square zero modulo X^(n+1). -/
theorem correction_square_jet (n : ℕ) (hn : 0< n) (z w : ℂ) :
    JetEq (n+1) ((C z*X^n)*(C w*X^n)) 0 := by
  rw [show (C z*X^n)*(C w*X^n)=C (z*w)*X^(n+n) by rw [pow_add,map_mul]; ring]
  exact jetEq_mono_shift _ _ _ (by omega)

/-- Finite formal derivative of the kth power at a unit series. This proof is
an induction in k, not an assumed formal inverse or a convergent binomial sum. -/
theorem root_correction_jet (n : ℕ) (hn : 0< n) (v : JetPoly) (hv : v.coeff 0=1)
    (k : ℕ) (z : ℂ) :
    JetEq (n+1) ((v+C z*X^n)^k) (v^k+C ((k:ℂ)*z)*X^n) := by
  induction k with
  | zero=> simp [jetEq_refl]
  | succ k ih=>
    have h0 := ih.mul (jetEq_refl (n+1) (v+C z*X^n))
    have hvk : (v^k).coeff 0=1 := by
      change constantCoeff (v^k)=1
      simp [map_pow,show constantCoeff v=1 from hv]
    have h1 := monomial_mul_unit_jet n z (v^k) hvk
    have h2 := monomial_mul_unit_jet n ((k:ℂ)*z) v hv
    have h3 := correction_square_jet n hn ((k:ℂ)*z) z
    have h4 := ((jetEq_refl (n+1) (v^(k+1))).add h1).add (h2.add h3)
    have h5 : (v^k+C ((k:ℂ)*z)*X^n)*(v+C z*X^n)=
        v^(k+1)+(C z*X^n)*v^k+((C ((k:ℂ)*z)*X^n)*v+(C ((k:ℂ)*z)*X^n)*(C z*X^n)) := by
      rw [pow_succ]; ring
    rw [←h5] at h4
    have hsum : v^(k+1)+C z*X^n+(C ((k:ℂ)*z)*X^n+0)=v^(k+1)+C (((k+1:ℕ):ℂ)*z)*X^n := by
      push_cast
      rw [show ((k:ℂ)+1)*z=(k:ℂ)*z+z by ring,map_add]
      ring
    rw [hsum] at h4
    simpa only [pow_succ] using h0.trans h4

/-- Concrete root recurrence. At step n>0 it fixes precisely coefficient n
while leaving all lower coefficients unchanged. No choice of roots of a
complex number is needed, because the required constant is 1. -/
def jetUnitRoot (k : ℕ) (u : JetPoly) : ℕ→JetPoly
  | 0 => 1
  | n+1 => let v := jetUnitRoot k u n
           v+C ((u.coeff (n+1)-(v^k).coeff (n+1))/(k:ℂ))*X^(n+1)

theorem jetUnitRoot_const (k : ℕ) (u : JetPoly) (n : ℕ) :
    (jetUnitRoot k u n).coeff 0=1 := by
  induction n with
  | zero=> simp [jetUnitRoot]
  | succ n ih=> simp [jetUnitRoot,coeff_C_mul_X_pow,ih]

theorem jetUnitRoot_spec (k : ℕ) (hk : 0< k) (u : JetPoly) (hu : u.coeff 0=1) (n : ℕ) :
    JetEq (n+1) ((jetUnitRoot k u n)^k) u := by
  induction n with
  | zero=>
    apply (jetEq_iff _ _ _).mpr
    intro i hi
    have : i=0 := by omega
    subst i
    simp [jetUnitRoot,hu]
  | succ n ih=>
    let v := jetUnitRoot k u n
    let z := (u.coeff (n+1)-(v^k).coeff (n+1))/(k:ℂ)
    have he := root_correction_jet (n+1) (by omega) v (jetUnitRoot_const k u n) k z
    have hlo : JetEq (n+1) (v^k+C ((k:ℂ)*z)*X^(n+1)) u := by
      exact ((jetEq_refl (n+1) (v^k)).add (jetEq_mono_shift _ _ _ le_rfl)).trans (by simpa [v] using ih)
    have hcoef : (v^k+C ((k:ℂ)*z)*X^(n+1)).coeff (n+1)=u.coeff (n+1) := by
      rw [coeff_add,coeff_C_mul_X_pow,if_pos rfl]
      dsimp [z]
      have hkn : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
      field_simp [hkn]
      ring
    exact he.trans (jetEq_succ hlo hcoef)

/-- c(z)=z*u(z)^(1/k), truncated to the requested accuracy. -/
def jetCoordinate (k D : ℕ) (u : JetPoly) : JetPoly := X*jetUnitRoot k u D

theorem jetCoordinate_linear (k D : ℕ) (u : JetPoly) :
    (jetCoordinate k D u).coeff 0=0 ∧ (jetCoordinate k D u).coeff 1=1 := by
  constructor
  · simp [jetCoordinate]
  · rw [jetCoordinate,show (1:ℕ)=0+1 by omega,coeff_X_mul,jetUnitRoot_const]

theorem jetCoordinate_pow (k D : ℕ) (hk : 0< k) (u : JetPoly) (hu : u.coeff 0=1) :
    JetEq D ((jetCoordinate k D u)^k) (X^k*u) := by
  rw [jetCoordinate,mul_pow]
  exact (jetEq_refl D (X^k)).mul ((jetUnitRoot_spec k hk u hu D).weaken (by omega))

/-- A polynomial with zero constant and linear coefficient 1 differs from X
by an X²-multiple. -/
theorem jet_linear_spec (c : JetPoly) (h0 : c.coeff 0=0) (h1 : c.coeff 1=1) :
    JetEq 2 c X := by
  apply (jetEq_iff _ _ _).mpr
  intro j hj
  interval_cases j <;> simp [h0,h1]

/-- Powers of a tangent-to-identity coordinate have their expected leading
coefficient, with one full further order of precision. -/
theorem jet_linear_pow (c : JetPoly) (h0 : c.coeff 0=0) (h1 : c.coeff 1=1) (n : ℕ) :
    JetEq (n+1) (c^n) (X^n) := by
  obtain ⟨u,hu⟩ := Polynomial.X_dvd_iff.mpr h0
  have hu1 : u.coeff 0=1 := by
    have he := congrArg (fun p : JetPoly=> p.coeff 1) hu
    change c.coeff 1 = (X * u).coeff (0+1) at he
    rw [coeff_X_mul, h1] at he
    exact he.symm
  have h := ((jetEq_iff 1 u 1).mpr (by intro i hi; have : i=0 := (by omega); simp [this,hu1])).pow n
  obtain ⟨w,hw⟩ := h
  rw [one_pow] at hw
  refine ⟨w,?_⟩
  calc
    c^n-X^n=X^n*(u^n-1) := by rw [hu,mul_pow]; ring
    _=X^(n+1)*w := by rw [hw,pow_succ]; ring

/-- Explicit left compositional inverse, constructed by coefficient correction.
Starting with X ensures the constant and linear coefficients remain fixed. -/
def jetLeftInverse (c : JetPoly) : ℕ→JetPoly
  | 0=> X
  | n+1=> let b := jetLeftInverse c n
         b-C ((b.comp c).coeff (n+2))*X^(n+2)

theorem jetLeftInverse_linear (c : JetPoly) (n : ℕ) :
    (jetLeftInverse c n).coeff 0=0 ∧ (jetLeftInverse c n).coeff 1=1 := by
  induction n with
  | zero=> simp [jetLeftInverse]
  | succ n ih=>
    constructor
    · simp [jetLeftInverse,coeff_C_mul_X_pow,ih.1]
    · have hn : (1:ℕ)≠n+2 := by omega
      simp [jetLeftInverse,coeff_C_mul_X_pow,hn,ih.2]

theorem jetLeftInverse_spec (c : JetPoly) (h0 : c.coeff 0=0) (h1 : c.coeff 1=1) (n : ℕ) :
    JetEq (n+2) ((jetLeftInverse c n).comp c) X := by
  induction n with
  | zero=> simpa [jetLeftInverse] using jet_linear_spec c h0 h1
  | succ n ih=>
    let b := jetLeftInverse c n
    let z := (b.comp c).coeff (n+2)
    have h := (jetEq_refl (n+3) (b.comp c)).sub
      ((jetEq_refl (n+3) (C z)).mul (jet_linear_pow c h0 h1 (n+2)))
    have hlo : JetEq (n+2) (b.comp c-C z*X^(n+2)) X := by
      exact ((jetEq_refl (n+2) (b.comp c)).sub (jetEq_mono_shift _ _ _ le_rfl)).trans (by simpa [b] using ih)
    have hcoef : (b.comp c-C z*X^(n+2)).coeff (n+2)=X.coeff (n+2) := by
      have hn : n+2≠1 := by omega
      simp [z,coeff_C_mul_X_pow,coeff_X,hn]
    have hh := h.trans (jetEq_succ hlo hcoef)
    simpa [jetLeftInverse,b,z,sub_comp,mul_comp,C_comp,pow_comp,X_comp,Nat.add_assoc] using hh

/-- The finite left inverse is also a right inverse. Construct a left inverse
of b itself and use associativity in the truncated composition monoid; this
avoids assuming injectivity or an analytic inverse theorem. -/
theorem jetLeftInverse_right (c : JetPoly) (h0 : c.coeff 0=0) (h1 : c.coeff 1=1) (D : ℕ) :
    JetEq D (c.comp (jetLeftInverse c D)) X := by
  let b := jetLeftInverse c D
  let e := jetLeftInverse b D
  have hb := jetLeftInverse_linear c D
  have he := jetLeftInverse_linear b D
  have hbc : JetEq D (b.comp c) X := (jetLeftInverse_spec c h0 h1 D).weaken (by omega)
  have heb : JetEq D (e.comp b) X := (jetLeftInverse_spec b hb.1 hb.2 D).weaken (by omega)
  have h1' : JetEq D ((e.comp b).comp c) c := by simpa using heb.comp_outer h0
  have h2' : JetEq D (e.comp (b.comp c)) e := by simpa using hbc.comp_inner e
  have hec : JetEq D e c := h2'.symm.trans (by simpa [comp_assoc] using h1')
  exact (hec.comp_outer hb.1).symm.trans heb

/-- The explicit root and inverse constructions produce the needed formal
coordinate identities at any finite cutoff. -/
theorem formal_coordinate_exists (D k : ℕ) (hk : 0< k) (u : JetPoly) (hu : u.coeff 0=1) :
    ∃ c b : JetPoly, c.coeff 0=0 ∧ c.coeff 1=1 ∧ b.coeff 0=0 ∧ b.coeff 1=1 ∧
      JetEq D (c^k) (X^k*u) ∧ JetEq D (b.comp c) X ∧ JetEq D (c.comp b) X := by
  let c := jetCoordinate k D u
  let b := jetLeftInverse c D
  have hc := jetCoordinate_linear k D u
  have hb := jetLeftInverse_linear c D
  exact ⟨c,b,hc.1,hc.2,hb.1,hb.2,jetCoordinate_pow k D hk u hu,
    (jetLeftInverse_spec c hc.1 hc.2 D).weaken (by omega),jetLeftInverse_right c hc.1 hc.2 D⟩

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: PowerTowerLimit.lean -/

/-! The norm-limit operator on each actual finite Lebesgue Lp, constructed
from `powerNodes`, with the same quantitative rate for its weighted adjoint.
The finite-node construction is not assumed as a parameter. This file does
not yet assert the final CommonPositivePair: compatibility, the L∞ endpoint,
and the arbitrary-vector sector windows have further obligations. Uncompiled. -/
noncomputable section
open Polynomial Filter MeasureTheory
open scoped Matrix BigOperators ComplexOrder Topology ENNReal
namespace PositiveInvariantSubspace.LJW

section Adjoints
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rawAdjoint_sub' (w : ι→ℝ) (A B : Matrix ι ι ℂ) :
    rawAdjoint w (A-B)=rawAdjoint w A-rawAdjoint w B := by
  ext i j
  simp [rawAdjoint,mul_sub]

theorem rawAdjoint_mul' (w : ι→ℝ) (hw : ∀ i,0< w i) (A B : Matrix ι ι ℂ) :
    rawAdjoint w (A*B)=rawAdjoint w B*rawAdjoint w A := by
  classical
  ext i j
  simp only [rawAdjoint,Matrix.mul_apply,star_sum,star_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  push_cast
  field_simp [show (w i:ℂ)≠0 from Complex.ofReal_ne_zero.mpr (hw i).ne',
    show (w k:ℂ)≠0 from Complex.ofReal_ne_zero.mpr (hw k).ne']
  <;> ring

theorem rawAdjoint_one' (w : ι→ℝ) (hw : ∀ i,0< w i) : rawAdjoint w (1 : Matrix ι ι ℂ)=1 := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [rawAdjoint,Matrix.one_apply,(hw i).ne']
  · simp [rawAdjoint,Matrix.one_apply,h,Ne.symm h]

theorem rawAdjoint_pow' (w : ι→ℝ) (hw : ∀ i,0< w i) (A : Matrix ι ι ℂ) (n : ℕ) :
    rawAdjoint w (A^n)=(rawAdjoint w A)^n := by
  induction n with
  | zero=> simpa using rawAdjoint_one' w hw
  | succ n ih=> rw [pow_succ,rawAdjoint_mul' w hw,ih,pow_succ']

theorem rawAdjoint_zero' (w : ι→ℝ) : rawAdjoint w (0 : Matrix ι ι ℂ)=0 := by
  ext i j
  simp [rawAdjoint]

theorem rawAdjoint_positive' (w : ι→ℝ) (hw : ∀ i,0< w i) (A : Matrix ι ι ℂ)
    (ha : ∀ i j,0≤ A i j) : ∀ i j,0≤ rawAdjoint w A i j := by
  intro i j
  unfold rawAdjoint
  have h : 0≤(w j/w i:ℝ) := div_nonneg (hw j).le (hw i).le
  apply mul_nonneg (by exact_mod_cast h)
  -- On the ordinary complex cone the conjugate of a nonnegative number
  -- is equal to that number, not a Hilbert adjoint positivity claim.
  have hA := ha j i
  have him : (A j i).im=0 := by
    exact (Complex.nonneg_iff.mp hA).2.symm
  have he : star (A j i)=A j i := by apply Complex.ext <;> simp [him]
  rwa [he]
end Adjoints

/-- Polynomial functional calculus through the nonunital raw lift. Zero
constant coefficient is necessary. Positive powers commute with the lift. -/
theorem rawHat_polynomial (g : CellLayout) (p : Exponent) (hp : p.val≠⊤) (n : ℕ)
    (A : RawMatrix g n) (q : ℂ[X]) (hq : q.coeff 0=0) :
    aeval (rawHat g p hp n A) q=rawHat g p hp n (aeval A q) := by
  let F : RawMatrix g n→ₗ[ℂ]Op ℂ (L p) :=
    {toFun:=rawHat g p hp n,
     map_add':=rawHat_add g p hp n,
     map_smul':=rawHat_smul g p hp n}
  have power (j : ℕ) : F (A^(j+1))=F A^(j+1) := rawHat_pow_succ g p hp n A j
  change aeval (F A) q=F (aeval A q)
  simp only [aeval_eq_sum_range,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j _
  cases j with
  | zero=> simp [hq]
  | succ j=> rw [power]

/-- Operator-norm polynomial estimate with the actual representative cost.
There is no restriction on the final operator being finite dimensional. -/
theorem norm_aeval_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T U : Op ℂ E) (hT : ‖T‖≤1) (hU : ‖U‖≤1) (q : ℂ[X]) :
    ‖aeval T q-aeval U q‖≤ rawPolyCost q*‖T-U‖ := by
  classical
  have eval (V : Op ℂ E) : aeval V q=∑ j ∈ q.support,q.coeff j • V^j := by
    conv_lhs=> rw [q.as_sum_support_C_mul_X_pow]
    simp [Algebra.algebraMap_eq_smul_one]
  rw [eval T,eval U,←Finset.sum_sub_distrib,rawPolyCost,Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ q.support,‖q.coeff j • T^j-q.coeff j • U^j‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j _
      rw [←smul_sub,norm_smul]
      calc
        _ ≤ ‖q.coeff j‖*((j:ℝ)*‖T-U‖) := mul_le_mul_of_nonneg_left
          (contraction_power_difference T U hT hU j) (norm_nonneg _)
        _ = _ := by ring

variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN
local notation "s" => powerNodes N hN

/-- The two sequences are determined by the same constructed finite matrices,
not separately chosen limits for each p. `b=true` denotes the paired adjoint
matrix sequence. -/
def powerStageMatrix (b : Bool) (n : ℕ) : RawMatrix g n :=
  if b then rawAdjoint (cellWeight g n) (s n).t else (s n).t

theorem powerStage_bound (b : Bool) (n : ℕ) :
    EndpointBound (cellWeight g n) (powerStageMatrix N hN b n) (s n).M := by
  cases b
  · exact (s n).bound
  · exact rawAdjoint_bound _ (cellWeight_pos g n) _ _ (s n).bound

theorem powerStage_positive (b : Bool) (n : ℕ) :
    ∀ i j,0≤ powerStageMatrix N hN b n i j := by
  cases b
  · exact (s n).positive
  · exact rawAdjoint_positive' _ (cellWeight_pos g n) _ (s n).positive

theorem powerStage_nil (b : Bool) (n : ℕ) :
    powerStageMatrix N hN b n^((g).d n)=0 := by
  have hn := rawLower_nilpotent (s n).t (s n).lower
  cases b
  · exact hn
  · simp only [powerStageMatrix,if_true]
    rw [←rawAdjoint_pow' _ (cellWeight_pos g n),hn,rawAdjoint_zero']

theorem powerStage_close (b : Bool) (n : ℕ) :
    EndpointBound (cellWeight g (n+1))
      (powerStageMatrix N hN b (n+1)-rawAlpha g n (powerStageMatrix N hN b n)) (s (n+1)).delta := by
  have h := (powerNodes_follows N hN n).close
  cases b
  · exact h
  · simp only [powerStageMatrix,if_true]
    rw [←rawAlpha_adjoint,←rawAdjoint_sub']
    exact rawAdjoint_bound _ (cellWeight_pos g (n+1)) _ _ h

variable (p : Exponent) (hp : p.val≠⊤)

def powerStageOp (b : Bool) (n : ℕ) : Op ℂ (L p) :=
  rawHat g p hp n (powerStageMatrix N hN b n)

theorem powerStageOp_contract (b : Bool) (n : ℕ) : ‖powerStageOp N hN p hp b n‖≤1 :=
  (rawHat_bound g p hp n _ _ (powerStage_bound N hN b n)).trans (s n).strict.le

theorem powerStageOp_step (b : Bool) (n : ℕ) :
    ‖powerStageOp N hN p hp b (n+1)-powerStageOp N hN p hp b n‖≤(s (n+1)).delta :=
  rawHat_step_bound g p hp n _ _ _ (powerStage_close N hN b n)

theorem powerStageOp_cauchy (b : Bool) : CauchySeq (powerStageOp N hN p hp b) := by
  apply cauchySeq_of_le_geometric (1/2) (s 1).delta (by norm_num)
  intro n
  rw [dist_comm,dist_eq_norm]
  exact (powerStageOp_step N hN p hp b n).trans (by
    have h := powerNodes_delta_decay N hN 1 n
    rw [Nat.add_comm 1 n] at h
    simpa [dyadic] using h)

theorem powerLimit_exists (b : Bool) :
    ∃ T : Op ℂ (L p), Tendsto (powerStageOp N hN p hp b) atTop (𝓝 T) :=
  cauchySeq_tendsto_of_complete (powerStageOp_cauchy N hN p hp b)

/-- A genuine norm limit at a finite exponent, not a finite-rank compression
nor an assumed positive operator. The choice is uniquely determined. -/
def powerLimit (b : Bool) : Op ℂ (L p) := (powerLimit_exists N hN p hp b).choose

theorem powerLimit_tendsto (b : Bool) :
    Tendsto (powerStageOp N hN p hp b) atTop (𝓝 (powerLimit N hN p hp b)) :=
  (powerLimit_exists N hN p hp b).choose_spec

theorem powerLimit_contract (b : Bool) : ‖powerLimit N hN p hp b‖≤1 :=
  le_of_tendsto (powerLimit_tendsto N hN p hp b).norm
    (.of_forall (powerStageOp_contract N hN p hp b))

/-- Exact 2δ_(n+1) error bound for both directions and every finite p. -/
theorem powerLimit_tail (b : Bool) (n : ℕ) :
    ‖powerLimit N hN p hp b-powerStageOp N hN p hp b n‖≤2*(s (n+1)).delta := by
  have hh : Tendsto (fun k : ℕ=> powerStageOp N hN p hp b (n+k)) atTop
      (𝓝 (powerLimit N hN p hp b)) := by
    have hs : Tendsto (fun k : ℕ=> n+k) atTop atTop := by simpa [Nat.add_comm] using tendsto_add_atTop_nat n
    exact (powerLimit_tendsto N hN p hp b).comp hs
  have bound (k : ℕ) : dist (powerStageOp N hN p hp b (n+k)) (powerStageOp N hN p hp b (n+k+1))
      ≤(s (n+1)).delta*(1/2:ℝ)^k := by
    rw [dist_comm,dist_eq_norm]
    exact (powerStageOp_step N hN p hp b (n+k)).trans (by
      rw [show n+k+1 = n+1+k by omega]
      simpa [dyadic] using powerNodes_delta_decay N hN (n+1) k)
  have h := dist_le_of_le_geometric_of_tendsto₀ (1/2) _ (by norm_num) bound hh
  norm_num [dist_comm,dist_eq_norm,div_eq_mul_inv,mul_comm] at h ⊢
  exact h

theorem powerStageOp_nil (b : Bool) (n : ℕ) : (powerStageOp N hN p hp b n)^((g).d n)=0 := by
  have hd : 0< (g).d n := (powerDimSeq N hN n).property.1
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  unfold powerStageOp
  rw [hj]
  exact rawHat_nilpotent g p hp n _ j (by rw [show j+1 = (g).d n from hj.symm]; exact powerStage_nil N hN b n)

theorem powerLimit_power_rate (b : Bool) (n : ℕ) :
    ‖(powerLimit N hN p hp b)^((g).d n)‖≤ dyadic ((n+1)*(g).d n) := by
  have he := contraction_power_difference (powerLimit N hN p hp b) (powerStageOp N hN p hp b n)
    (powerLimit_contract N hN p hp b) (powerStageOp_contract N hN p hp b n) ((g).d n)
  rw [powerStageOp_nil N hN p hp b n,sub_zero] at he
  calc
    _ ≤ ((g).d n:ℝ)*‖powerLimit N hN p hp b-powerStageOp N hN p hp b n‖ := he
    _ ≤ ((g).d n:ℝ)*(2*(s (n+1)).delta) := mul_le_mul_of_nonneg_left (powerLimit_tail N hN p hp b n) (by positivity)
    _ = 2*((g).d n:ℝ)*(s (n+1)).delta := by ring
    _ ≤ _ := (powerNodes_budget N hN n).2.2

/-- Both limit directions are actually quasinilpotent on each finite Lp.
Adapt the pinned upstream `limit_quasinilpotent`, keeping the true dimensions. -/
theorem powerLimit_quasinilpotent (b : Bool) : spectralRadius ℂ (powerLimit N hN p hp b)=0 := by
  let T := powerLimit N hN p hp b
  have bound (n : ℕ) : spectralRadius ℂ T≤ ENNReal.ofReal (dyadic (n+1)) := by
    have hd : 0< (g).d n := (powerDimSeq N hN n).property.1
    apply (ENNReal.rpow_le_rpow_iff (show 0<((g).d n:ℝ) by exact_mod_cast hd)).mp
    rw [ENNReal.rpow_natCast,ENNReal.rpow_natCast,←ENNReal.ofReal_pow (by unfold dyadic; positivity)]
    calc
      spectralRadius ℂ T^((g).d n) ≤ spectralRadius ℂ (T^((g).d n)) := spectrum.spectralRadius_pow_le _ _ hd.ne'
      _ ≤ _ := spectralRadius_le_nnnorm _
      _ = ENNReal.ofReal ‖T^((g).d n)‖ := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (dyadic (n+1)^((g).d n)) := by
        apply ENNReal.ofReal_le_ofReal
        simpa [T,dyadic,pow_mul] using powerLimit_power_rate N hN p hp b n
  have hz : Tendsto (fun n=> dyadic (n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  exact le_antisymm (by simpa using ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto 0).comp hz) bound) bot_le

/-- All norm-one finite ideal elements have an actual polynomial on the
limit with vanishing error, using the chosen stage cost. This is the
polynomial-lift bridge for the final transitivity proof. -/
theorem powerLimit_polynomial (n k : ℕ) (hk : 0< k) (A : RawMatrix g n)
    (hA : RawPowerBall (cellWeight g n) (s n).t k A) :
    ∃ q : ℂ[X], ‖rawHat g p hp n A-aeval ((powerLimit N hN p hp false)^k) q‖≤ nodeGamma N hN (s n) := by
  obtain ⟨u,hus,hue,huc⟩ := (s n).rep k A hA
  obtain ⟨q,_,hq⟩ := powerSupported_eval (powerLimit N hN p hp false) k hk u hus
  have hz : u.coeff 0=0 := by by_contra h; have := (hus 0 h).1; omega
  have hhat : aeval (powerStageOp N hN p hp false n) u=rawHat g p hp n A := by
    rw [powerStageOp,show powerStageMatrix N hN false n=(s n).t from rfl,
      rawHat_polynomial g p hp n _ _ hz,hue]
  refine ⟨q,?_⟩
  rw [hq,←hhat,norm_sub_rev]
  calc
    _ ≤ rawPolyCost u*‖powerLimit N hN p hp false-powerStageOp N hN p hp false n‖ :=
      norm_aeval_difference _ _ (powerLimit_contract N hN p hp false) (powerStageOp_contract N hN p hp false n) u
    _ ≤ (s n).cost*(2*(s (n+1)).delta) := mul_le_mul huc (powerLimit_tail N hN p hp false n)
      (norm_nonneg _) (s n).cost_pos.le
    _ = 2*(s n).cost*(s (n+1)).delta := by ring
    _ ≤ _ := (powerNodes_budget N hN n).2.1

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalRootTrace.lean -/

/-! The root average is made a literal polynomial in a=X^k*u modulo X^D.
We decimate in the tangent coordinate, which avoids a separate group-action
quotient. The coefficient computation holds over the finite polynomial ring,
without evaluating any divergent scalar series. Uncompiled proof scripts. -/
noncomputable section
open Polynomial
open scoped BigOperators
namespace PositiveInvariantSubspace.LJW

/-- Filter a polynomial by rotations in its argument. -/
def jetRotateAverage (k : ℕ) (ζ : ℂ) (p : JetPoly) : JetPoly :=
  C ((k:ℂ)⁻¹) * ∑ i ∈ Finset.range k, p.comp (C (ζ^i)*X)

theorem coeff_rotation (p : JetPoly) (ω : ℂ) (n : ℕ) :
    (p.comp (C ω*X)).coeff n=p.coeff n*ω^n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,hp,hq,coeff_add,add_mul]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,←map_pow,←mul_assoc,←map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    by_cases h : n=j
    · subst n; simp [coeff_C_mul_X_pow]
    · simp [coeff_C_mul_X_pow,h]

theorem primitive_root_filter {k : ℕ} {ζ : ℂ} (hk : 0< k) (hζ : IsPrimitiveRoot ζ k) (n : ℕ) :
    (k:ℂ)⁻¹ * (∑ i ∈ Finset.range k,(ζ^i)^n) = if k∣n then 1 else 0 := by
  have hkn : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
  have hpow (i : ℕ) : (ζ^i)^n=(ζ^n)^i := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  simp only [hpow]
  by_cases h : k∣n
  · rw [if_pos h,(hζ.pow_eq_one_iff_dvd n).mpr h]
    simp [hkn]
  · rw [if_neg h]
    have hz : ζ^n≠1 := fun he=> h ((hζ.pow_eq_one_iff_dvd n).mp he)
    have hzk : (ζ^n)^k=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
    have he := geom_sum_mul (ζ^n) k
    rw [hzk,sub_self] at he
    have hs := (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hz)
    rw [hs,mul_zero]

theorem jetRotateAverage_coeff {k : ℕ} {ζ : ℂ} (hk : 0< k) (hζ : IsPrimitiveRoot ζ k)
    (p : JetPoly) (n : ℕ) :
    (jetRotateAverage k ζ p).coeff n=if k∣n then p.coeff n else 0 := by
  rw [jetRotateAverage,coeff_C_mul,finsetSum_coeff]
  simp only [coeff_rotation,←Finset.mul_sum]
  rw [show (k:ℂ)⁻¹*(p.coeff n*∑ i ∈ Finset.range k,(ζ^i)^n)=
      p.coeff n*((k:ℂ)⁻¹*∑ i ∈ Finset.range k,(ζ^i)^n) by ring,
    primitive_root_filter hk hζ n]
  split <;> simp

/-- Recover the quotient-variable polynomial, with the actual finite cutoff. -/
def jetDecimate (D k : ℕ) (p : JetPoly) : JetPoly :=
  ∑ i : Fin D,C (p.coeff (k*i.val))*X^i.val

theorem jetDecimate_coeff (D k : ℕ) (p : JetPoly) (j : ℕ) :
    (jetDecimate D k p).coeff j=if j< D then p.coeff (k*j) else 0 := by
  classical
  unfold jetDecimate
  rw [finsetSum_coeff]
  by_cases hj : j< D
  · rw [if_pos hj,Finset.sum_eq_single (⟨j,hj⟩ : Fin D)]
    · simp [coeff_C_mul_X_pow]
    · intro i _ hi
      have hn : j≠i.val := fun h=> hi (Fin.ext h.symm)
      simp [coeff_C_mul_X_pow,hn]
    · simp
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i _
    have hn : j≠i.val := by omega
    simp [coeff_C_mul_X_pow,hn]

/-- Direct coefficient decimation. No assertion of analytic invariance is
needed: we identify the rotation average coefficient by coefficient. -/
theorem jetRotateAverage_decimate {k : ℕ} {ζ : ℂ} (hk : 0< k) (hζ : IsPrimitiveRoot ζ k)
    (D : ℕ) (p : JetPoly) : JetEq D (jetRotateAverage k ζ p) ((jetDecimate D k p).comp (X^k)) := by
  classical
  apply (jetEq_iff _ _ _).mpr
  intro n hn
  rw [jetRotateAverage_coeff hk hζ]
  have he : (jetDecimate D k p).comp (X^k)=∑ i : Fin D,C (p.coeff (k*i.val))*X^(k*i.val) := by
    unfold jetDecimate
    simp only [sum_comp,mul_comp,C_comp,pow_comp,X_comp,←pow_mul]
  rw [he,finsetSum_coeff]
  by_cases h : k∣n
  · obtain ⟨j,hj⟩ := h
    have hjD : j< D := by
      have hjn : j≤ k*j := by simpa using Nat.mul_le_mul_right j (show 1≤ k by omega)
      omega
    let i : Fin D := ⟨j,hjD⟩
    rw [if_pos ⟨j,hj⟩,Finset.sum_eq_single i]
    · simp [coeff_C_mul_X_pow,i,hj]
    · intro l _ hl
      have hne : n≠k*l.val := by
        intro he
        apply hl
        apply Fin.ext
        apply Nat.eq_of_mul_eq_mul_left hk
        exact he.symm.trans hj
      simp [coeff_C_mul_X_pow,hne]
    · simp
  · rw [if_neg h]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have he : n≠k*i.val := fun he=> h ⟨i.val,he⟩
    simp [coeff_C_mul_X_pow,he]

theorem comp_coeff_zero (p q : JetPoly) (hq : q.coeff 0=0) :
    (p.comp q).coeff 0=p.coeff 0 := by
  rw [coeff_zero_eq_eval_zero,eval_comp,←coeff_zero_eq_eval_zero,hq,coeff_zero_eq_eval_zero]

/-- θω=b(ωc) where b is the formal coordinate inverse. -/
def jetBranch (c b : JetPoly) (ω : ℂ) : JetPoly := b.comp (C ω*c)

theorem jetBranch_linear (c b : JetPoly) (hc0 : c.coeff 0=0) (hc1 : c.coeff 1=1)
    (hb0 : b.coeff 0=0) (hb1 : b.coeff 1=1) (ω : ℂ) :
    (jetBranch c b ω).coeff 0=0 ∧ (jetBranch c b ω).coeff 1=ω := by
  have hq0 : (C ω*c).coeff 0=0 := by simp [hc0]
  have hq1 : (C ω*c).coeff 1=ω := by simp [hc1]
  refine ⟨by rw [jetBranch,comp_coeff_zero _ _ hq0,hb0],?_⟩
  obtain ⟨v,hv⟩ := Polynomial.X_dvd_iff.mpr hb0
  have hv0 : v.coeff 0=1 := by
    have he := congrArg (fun p : JetPoly=> p.coeff 1) hv
    change b.coeff 1 = (X * v).coeff (0+1) at he
    rw [coeff_X_mul, hb1] at he
    exact he.symm
  rw [jetBranch,hv,mul_comp,X_comp,mul_coeff_one,hq0,hq1,comp_coeff_zero _ _ hq0,hv0]
  ring

theorem jetBranch_preserves {D k : ℕ} (c b a : JetPoly) (hc : c.coeff 0=0)
    (hb : b.coeff 0=0) (hcb : JetEq D (c.comp b) X) (ha : JetEq D (c^k) a)
    (ω : ℂ) (hω : ω^k=1) : JetEq D (a.comp (jetBranch c b ω)) a := by
  have hrot : (C ω*c).coeff 0=0 := by simp [hc]
  have hθ0 : (jetBranch c b ω).coeff 0=0 := by rw [jetBranch,comp_coeff_zero _ _ hrot,hb]
  have hθ : JetEq D (c.comp (jetBranch c b ω)) (C ω*c) := by
    simpa [jetBranch,comp_assoc] using hcb.comp_outer hrot
  have hpow : JetEq D ((c^k).comp (jetBranch c b ω)) (c^k) := by
    have h := hθ.pow k
    rw [show (C ω*c)^k=c^k by rw [mul_pow,←map_pow,hω,map_one,one_mul]] at h
    simpa [pow_comp] using h
  exact (ha.symm.comp_outer hθ0).trans (hpow.trans ha)

/-- The actual selector's polynomial in the quotient variable, for any
polynomial h used as the raw companion selector. -/
def nonlinearTraceRep (D k : ℕ) (a b h : JetPoly) : JetPoly :=
  jetDecimate D k ((a.comp h).comp b)

def nonlinearTrace (k : ℕ) (ζ : ℂ) (a c b h : JetPoly) : JetPoly :=
  C ((k:ℂ)⁻¹)*∑ i ∈ Finset.range k,a.comp (h.comp (jetBranch c b (ζ^i)))

/-- Main root-average algebra identity. The output is a polynomial in a,
not just a polynomial in the underlying nilpotent matrix. -/
theorem nonlinearTrace_rep {D k : ℕ} {ζ : ℂ} (hk : 0< k) (hζ : IsPrimitiveRoot ζ k)
    (a c b h : JetPoly) (hc0 : c.coeff 0=0) (ha : JetEq D (c^k) a) :
    JetEq D (nonlinearTrace k ζ a c b h) ((nonlinearTraceRep D k a b h).comp a) := by
  have he : nonlinearTrace k ζ a c b h=(jetRotateAverage k ζ ((a.comp h).comp b)).comp c := by
    simp [nonlinearTrace,jetRotateAverage,jetBranch,mul_comp,C_comp,sum_comp,comp_assoc,X_comp]
  rw [he]
  have hh := (jetRotateAverage_decimate hk hζ D ((a.comp h).comp b)).comp_outer hc0
  have h' := ha.comp_inner (nonlinearTraceRep D k a b h)
  exact (by simpa [nonlinearTraceRep,comp_assoc,pow_comp,X_comp] using hh :
    JetEq D ((jetRotateAverage k ζ ((a.comp h).comp b)).comp c)
      ((nonlinearTraceRep D k a b h).comp (c^k))).trans h'

theorem nonlinearTraceRep_const (D k : ℕ) (a b h : JetPoly) (ha : a.coeff 0=0)
    (hb : b.coeff 0=0) (hh : h.coeff 0=0) : (nonlinearTraceRep D k a b h).coeff 0=0 := by
  unfold nonlinearTraceRep
  rw [jetDecimate_coeff]
  by_cases hD : 0< D
  · rw [if_pos hD,Nat.mul_zero,comp_coeff_zero _ _ hb,comp_coeff_zero _ _ hh,ha]
  · simp [hD]

/-- Both patches lie in s² C[s], not merely in the algebra including a
constant. This is the condition needed for the old binary patch machinery. -/
theorem nonlinearTrace_patch_support (D k : ℕ) (a b h : JetPoly) (ha : a.coeff 0=0)
    (hb : b.coeff 0=0) (hh : h.coeff 0=0) :
    X^2 ∣ X*nonlinearTraceRep D k a b h ∧
    X^2 ∣ X^2-X*nonlinearTraceRep D k a b h := by
  obtain ⟨r,hr⟩ := Polynomial.X_dvd_iff.mpr (nonlinearTraceRep_const D k a b h ha hb hh)
  constructor
  · exact ⟨r,by rw [hr]; ring⟩
  · exact ⟨1-r,by rw [hr]; ring⟩

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: PowerTowerPatch.lean -/

/-! Actual finite matrices realizing arbitrary late binary patches. The
finite tree is allowed to choose a different polynomial at each leaf. The
error is independent of the number of leaves. Uncompiled source. -/
noncomputable section
open Polynomial Filter
open scoped BigOperators Matrix Topology
namespace PositiveInvariantSubspace.LJW

variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN
local notation "s" => powerNodes N hN

/-- Two independent old-coordinate blocks, transported to the actual next
cell layout. -/
def powerDup (n : ℕ) (A B : RawMatrix g n) : RawMatrix g (n+1) :=
  fun i j => duplicateMatrix (κ:=Fin ((g).extra n)) A B
    (((g).slots n).symm i) (((g).slots n).symm j)

@[simp] theorem powerDup_slots (n : ℕ) (A B : RawMatrix g n)
    (i j : (Fin ((g).d n) × Bool) ⊕ Fin ((g).extra n)) :
    powerDup N hN n A B ((g).slots n i) ((g).slots n j)=duplicateMatrix A B i j := by
  simp [powerDup]

/-- The actual two padded corners in `nodeSuccessor_exists` agree with the
arbitrary-branch duplication, not merely with identical replication. -/
theorem powerDup_corners (n : ℕ) (A B : RawMatrix g n) :
    powerDup N hN n A B=paddedMatrix (stepLeft N hN n) A+paddedMatrix (stepRight N hN n) B := by
  let e := stepLeft N hN n
  let f := stepRight N hN n
  have hsep : ∀ i j,e i≠f j := stepCopies_separate N hN n
  have hleft (i : Fin ((g).d n)) : (g).slots n (.inl (i,false))=e i := powerSlots_left N hN n i
  have hright (i : Fin ((g).d n)) : (g).slots n (.inl (i,true))=f i := powerSlots_right N hN n i
  have freshL (a : Fin ((g).extra n)) : (g).slots n (.inr a)∉Set.range e := by
    rintro ⟨i,hi⟩
    have := ((g).slots n).injective ((hleft i).trans hi)
    cases this
  have freshR (a : Fin ((g).extra n)) : (g).slots n (.inr a)∉Set.range f := by
    rintro ⟨i,hi⟩
    have := ((g).slots n).injective ((hright i).trans hi)
    cases this
  have noL (i : Fin ((g).d n)) : f i∉Set.range e := fun ⟨j,h⟩=> hsep j i h
  have noR (i : Fin ((g).d n)) : e i∉Set.range f := fun ⟨j,h⟩=> hsep i j h.symm
  ext a b
  obtain ⟨a,rfl⟩ := ((g).slots n).surjective a
  obtain ⟨b,rfl⟩ := ((g).slots n).surjective b
  change powerDup N hN n A B ((g).slots n a) ((g).slots n b)=_
  rw [powerDup_slots]
  change _ = paddedMatrix e A ((g).slots n a) ((g).slots n b) + paddedMatrix f B ((g).slots n a) ((g).slots n b)
  rcases a with ⟨i,a⟩|a <;> rcases b with ⟨j,b⟩|b
  · cases a <;> cases b
    · simp [duplicateMatrix,hleft,paddedMatrix_row_zero f B (e i) (noR i)]
      exact (paddedMatrix_apply e A i j).symm
    · simp [duplicateMatrix,hleft,hright,paddedMatrix_col_zero e A (f j) (noL j),paddedMatrix_row_zero f B (e i) (noR i)]
    · simp [duplicateMatrix,hleft,hright,paddedMatrix_col_zero f B (e j) (noR j),paddedMatrix_row_zero e A (f i) (noL i)]
    · simp [duplicateMatrix,hright,paddedMatrix_row_zero e A (f i) (noL i)]
      exact (paddedMatrix_apply f B i j).symm
  · erw [paddedMatrix_col_zero e A _ (freshL b),paddedMatrix_col_zero f B _ (freshR b),zero_add]
    rfl
  · erw [paddedMatrix_row_zero e A _ (freshL a),paddedMatrix_row_zero f B _ (freshR a),zero_add]
    rfl
  · erw [paddedMatrix_row_zero e A _ (freshL a),paddedMatrix_row_zero f B _ (freshR a),zero_add]
    rfl

theorem powerDup_bound (n : ℕ) (A B : RawMatrix g n) (M : ℝ)
    (hA : EndpointBound (cellWeight g n) A M) (hB : EndpointBound (cellWeight g n) B M) :
    EndpointBound (cellWeight g (n+1)) (powerDup N hN n A B) M := by
  classical
  let f : Fin ((g).extra n) → ℝ := fun _ => towerWidth g n
  have hd := duplicate_bound (cellWeight g n) f A B M (fun _ => (towerWidth_pos g n).le) hA hB
  refine ⟨hA.1,?_,?_⟩
  · intro i
    obtain ⟨a,rfl⟩ := ((g).slots n).surjective i
    rw [←((g).slots n).sum_comp (fun j=>‖powerDup N hN n A B ((g).slots n a) j‖)]
    simpa only [powerDup_slots] using hd.2.1 a
  · intro j
    obtain ⟨a,rfl⟩ := ((g).slots n).surjective j
    rw [←((g).slots n).sum_comp (fun i=> cellWeight g (n+1) i*‖powerDup N hN n A B i ((g).slots n a)‖)]
    simpa only [cellWeight_slots,powerDup_slots,f] using hd.2.2 a

theorem powerDup_diff (n : ℕ) (A B C D : RawMatrix g n) :
    powerDup N hN n A B-powerDup N hN n C D=powerDup N hN n (A-C) (B-D) := by
  ext i j
  obtain ⟨i,rfl⟩ := ((g).slots n).surjective i
  obtain ⟨j,rfl⟩ := ((g).slots n).surjective j
  simp only [Matrix.sub_apply,powerDup_slots]
  exact congrFun (congrFun (duplicate_diff (κ:=Fin ((g).extra n)) A B C D) i) j

def towerPowerBall (k n : ℕ) : Set (RawMatrix g n) :=
  {A | RawPowerBall (cellWeight g n) (s n).t k A}

theorem towerPowerBall_zero (k n : ℕ) : (0 : RawMatrix g n)∈towerPowerBall N hN k n := by
  refine ⟨endpoint_zero _ 1 zero_le_one (fun i=>(cellWeight_pos g n i).le),0,?_,by simp⟩
  intro j hj
  simp at hj

/-- All fixed k occur at every sufficiently late step, since stageK is a
factorial, not a sequence of unrelated moduli. -/
theorem stageK_dvd_of_le (k n : ℕ) (hk : 0< k) (hkn : k≤ n+1) : k∣stageK n :=
  Nat.dvd_factorial hk hkn

abbrev PowerTree (k base depth : ℕ) :=
  PatchTree (towerPowerBall N hN k) base depth

theorem powerTree_bound {k base depth : ℕ} (T : PowerTree N hN k base depth) :
    EndpointBound (cellWeight g (base+depth)) (patchTarget (powerDup N hN) T) 1 := by
  induction T with
  | leaf A hA=> exact hA.1
  | @fork d A B hA hB=> exact powerDup_bound N hN (base+d) _ _ 1 hA hB

/-- Actual multilevel Split with fixed base stage and independent leaves.
No growth in the error with the number of copies. -/
theorem powerTree_exists {k base depth : ℕ} (hk : 0< k) (hkb : k≤ base+1)
    (T : PowerTree N hN k base depth) :
    ∃ A∈towerPowerBall N hN k (base+depth),
      EndpointBound (cellWeight g (base+depth)) (A-patchTarget (powerDup N hN) T)
        ((s base).mu*(2*dyadic (base+4))) := by
  -- Induct directly on the actual tree so that every step is at least base.
  have aux {d : ℕ} (P : PowerTree N hN k base d) :
      ∃ A∈towerPowerBall N hN k (base+d),
        EndpointBound (cellWeight g (base+d)) (A-patchTarget (powerDup N hN) P)
          (∑ j ∈ Finset.range d,nodeGamma N hN (s (base+j))) := by
    induction P with
    | leaf A hA=>
      refine ⟨A,hA,?_⟩
      simpa [patchTarget] using endpoint_zero (cellWeight g base) 0 le_rfl (fun i=>(cellWeight_pos g base i).le)
    | @fork d left right ihL ihR=>
      obtain ⟨A,hA,herrA⟩ := ihL
      obtain ⟨B,hB,herrB⟩ := ihR
      obtain ⟨C,hC,herr⟩ := (powerNodes_follows N hN (base+d)).split k hk
        (stageK_dvd_of_le k (base+d) hk (by omega)) A B hA hB
      rw [←powerDup_corners N hN (base+d) A B] at herr
      have he := powerDup_bound N hN (base+d) _ _ _ herrA herrB
      rw [←powerDup_diff N hN (base+d)] at he
      have hh := endpoint_triangle (cellWeight g (base+d+1)) (fun i=>(cellWeight_pos g (base+d+1) i).le)
        C (powerDup N hN (base+d) A B)
        (powerDup N hN (base+d) (patchTarget (powerDup N hN) left) (patchTarget (powerDup N hN) right)) _ _ herr he
      refine ⟨C,hC,?_⟩
      simpa only [patchTarget,Finset.sum_range_succ,add_comm (nodeGamma N hN (s (base+d)))] using! hh
  obtain ⟨A,hA,herr⟩ := aux T
  exact ⟨A,hA,endpoint_mono (fun i=>(cellWeight_pos g (base+depth) i).le) herr (powerNodes_split_tail N hN base depth)⟩

/-- The actual polynomial at the limit corresponding to an arbitrary late
patch. This is the operator part of the fixed-window argument. -/
theorem powerTree_limit_approx (p : Exponent) (hp : p.val≠⊤) {k base depth : ℕ}
    (hk : 0< k) (hkb : k≤ base+1) (T : PowerTree N hN k base depth) :
    ∃ (q : ℂ[X]) (B : Op ℂ (L p)), ‖B‖≤1 ∧
      ‖rawHat g p hp (base+depth) (patchTarget (powerDup N hN) T)-B‖≤(s base).mu*(2*dyadic (base+4)) ∧
      ‖B-aeval ((powerLimit N hN p hp false)^k) q‖≤ nodeGamma N hN (s (base+depth)) := by
  obtain ⟨A,hA,herr⟩ := powerTree_exists N hN hk hkb T
  obtain ⟨q,hq⟩ := powerLimit_polynomial N hN p hp (base+depth) k hk A hA
  refine ⟨q,rawHat g p hp (base+depth) A,rawHat_bound g p hp _ _ _ hA.1,?_,hq⟩
  rw [norm_sub_rev,←rawHat_sub]
  exact rawHat_bound g p hp _ _ _ herr

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalTailBudget.lean -/

/-! The run09 tail budget, with a pointwise geometric majorant rather than
an infinite partition into blocks. The stronger tolerance is affordable:
the next dimension and the finite sum of envelope coefficients are known
before the next matrix is constructed. These source proofs are uncompiled. -/
noncomputable section
open Polynomial Filter
open scoped BigOperators Topology
namespace PositiveInvariantSubspace.LJW

/-- Coefficient number j is the coefficient of X^(j+1). -/
def formalHeadWeight (B : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (d-1), ((j+1:ℕ):ℝ)*B j

def formalNextWeight (B : ℕ → ℝ) (D : ℕ) : ℝ :=
  ∑ j ∈ Finset.range D, B j

theorem formalHeadWeight_nonneg (B : ℕ → ℝ) (hB : ∀ j,0≤ B j) (d : ℕ) :
    0≤ formalHeadWeight B d := by
  unfold formalHeadWeight
  exact Finset.sum_nonneg (fun j _=> mul_nonneg (by positivity) (hB j))

theorem formalNextWeight_nonneg (B : ℕ → ℝ) (hB : ∀ j,0≤ B j) (D : ℕ) :
    0≤ formalNextWeight B D := by
  exact Finset.sum_nonneg (fun j _=> hB j)

theorem formalNextWeight_term (B : ℕ → ℝ) (hB : ∀ j,0≤ B j) {j D : ℕ} (hj : j< D) :
    B j≤ formalNextWeight B D :=
  Finset.single_le_sum (fun i _=> hB i) (Finset.mem_range.mpr hj)

theorem formalDyadic_pos (n : ℕ) : 0< dyadic n := by unfold dyadic; positivity

theorem formalDyadic_antitone {a b : ℕ} (h : a≤ b) : dyadic b≤ dyadic a := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold dyadic
  rw [pow_add]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

theorem formalMajorant_sum (m : ℝ) : HasSum (fun j : ℕ=> m*dyadic (j+3)) (m/4) := by
  convert hasSum_geometric_two.mul_left (m/8) using 1
  · funext j
    simp only [dyadic,pow_add]
    norm_num
    ring
  · ring

/-- An explicit affordable next tolerance. `cap` includes the ordinary
halving, polynomial, and spectral-radius budgets from the old tower.
The head constraint and the coefficient-growth constraint are both NEW. -/
def formalExtraDelta (cap e m H W d C : ℝ) (D : ℕ) : ℝ :=
  min cap (min (e/(4*(C+1)*(H+1)))
    (m*dyadic (D+3)/(2*(d+1)*(W+1))))

theorem formalExtraDelta_spec (cap e m H W d C : ℝ) (D : ℕ)
    (hc : 0< cap) (he : 0< e) (hm : 0< m) (hH : 0≤ H) (hW : 0≤ W)
    (hd : 0≤ d) (hC : 0≤ C) :
    let δ := formalExtraDelta cap e m H W d C D
    0<δ ∧ δ≤ cap ∧ 2*C*H*δ≤ e/2 ∧ 2*d*W*δ≤ m*dyadic (D+3) := by
  dsimp only
  let δ := formalExtraDelta cap e m H W d C D
  have h1 : 0<4*(C+1)*(H+1) := by positivity
  have h2 : 0<2*(d+1)*(W+1) := by positivity
  have hδ : 0<δ := lt_min hc (lt_min (div_pos he h1)
    (div_pos (mul_pos hm (formalDyadic_pos _)) h2))
  have hδ1 : δ≤ e/(4*(C+1)*(H+1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ≤ m*dyadic (D+3)/(2*(d+1)*(W+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hA := (le_div_iff₀ h1).mp hδ1
  have hB := (le_div_iff₀ h2).mp hδ2
  have hCH : C*H≤(C+1)*(H+1) := by nlinarith
  have hdW : d*W≤(d+1)*(W+1) := by nlinarith
  have ha := mul_le_mul_of_nonneg_left hCH (show 0≤4*δ by positivity)
  have hb := mul_le_mul_of_nonneg_left hdW (show 0≤2*δ by positivity)
  refine ⟨hδ,min_le_left _ _,?_,?_⟩ <;> nlinarith

/-- The next dimensions exhaust all degrees; no upper bound on their growth
is used. Starting at any fixed stage is important for the tail estimate. -/
theorem formal_degree_block (d : ℕ→ℕ) (hd : ∀ n,n+1≤ d n)
    (n j : ℕ) (hj : d n≤ j) : ∃ l, n≤ l ∧ d l≤ j ∧ j< d (l+1) := by
  have aux (t : ℕ) : j< d (n+t+1) → ∃ l,n≤ l ∧ d l≤ j ∧ j< d (l+1) := by
    induction t with
    | zero => intro h; exact ⟨n,le_rfl,hj,by simpa using h⟩
    | succ t ih =>
      intro h
      by_cases hh : j< d (n+t+1)
      · exact ih hh
      · refine ⟨n+t+1,by omega,le_of_not_gt hh,?_⟩
        convert h using 1 <;> omega
  exact aux j (by have := hd (n+j+1); omega)

section Series
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
local notation "End" => Op ℂ E

/-- The new tolerance controls every single term of the whole infinite
series, simultaneously at every fixed earlier stage. In particular this
proof does not exchange infinite sums over blocks. -/
theorem formal_envelope_pointwise (T : End) (A : ℕ→End) (hT : ‖T‖≤1)
    (hA : ∀ n,‖A n‖≤1) (d : ℕ→ℕ) (hd : ∀ n,n+1≤ d n)
    (hNil : ∀ n,A n^d n=0) (δ m B : ℕ→ℝ)
    (hm : Antitone m) (hm0 : ∀ n,0≤ m n) (hB : ∀ j,0≤ B j)
    (hδ : ∀ n,0≤δ n) (hclose : ∀ n,‖T-A n‖≤2*δ (n+1))
    (hbudget : ∀ n,2*(d n:ℝ)*formalNextWeight B (d (n+1))*δ (n+1)≤
      m n*dyadic (d (n+1)+3)) (n j : ℕ) (hj : d n≤ j+1) :
    B j*‖T^(j+1)‖≤ m n*dyadic (j+3) := by
  obtain ⟨l,hnl,hl,hj'⟩ := formal_degree_block d hd n (j+1) hj
  have hpow := near_nilpotent_power_bound T (A l) hT (hA l) (hNil l) hl
  have hpow' : ‖T^(j+1)‖≤(d l:ℝ)*(2*δ (l+1)) :=
    hpow.trans (mul_le_mul_of_nonneg_left (hclose l) (by positivity))
  have hterm := formalNextWeight_term B hB (show j< d (l+1) by omega)
  calc
    _ ≤ formalNextWeight B (d (l+1))*((d l:ℝ)*(2*δ (l+1))) :=
      mul_le_mul hterm hpow' (norm_nonneg _) (formalNextWeight_nonneg B hB _)
    _ = 2*(d l:ℝ)*formalNextWeight B (d (l+1))*δ (l+1) := by ring
    _ ≤ m l*dyadic (d (l+1)+3) := hbudget l
    _ ≤ m n*dyadic (j+3) := mul_le_mul (hm hnl)
      (formalDyadic_antitone (by omega)) (formalDyadic_pos _).le (hm0 n)

/-- Common geometric pointwise domination implies the actual total bound
1/4 on the maximum of two endpoint power norms. -/
theorem formal_endpoint_envelope (B u v : ℕ→ℝ) (hB : ∀ j,0≤ B j)
    (hu : ∀ j,0≤ u j) (hv : ∀ j,0≤ v j)
    (hu' : ∀ j,B j*u j≤ dyadic (j+3)) (hv' : ∀ j,B j*v j≤ dyadic (j+3)) :
    Summable (fun j=> B j*max (u j) (v j)) ∧
      (∑' j,B j*max (u j) (v j))≤1/4 := by
  have hmajor : HasSum (fun j : ℕ=> dyadic (j+3)) (1/4) := by
    simpa using formalMajorant_sum 1
  have hnon (j : ℕ) : 0≤ B j*max (u j) (v j) :=
    mul_nonneg (hB j) ((hu j).trans (le_max_left _ _))
  have hle (j : ℕ) : B j*max (u j) (v j)≤ dyadic (j+3) := by
    rcases le_total (u j) (v j) with h|h
    · rw [max_eq_right h]; exact hv' j
    · rw [max_eq_left h]; exact hu' j
  have hs := hmajor.summable.of_nonneg_of_le hnon hle
  exact ⟨hs,(hs.tsum_le_tsum hle hmajor.summable).trans_eq hmajor.tsum_eq⟩

/-- The finite truncation representing a series on a d-nilpotent. -/
def formalHeadPoly (a : ℕ→ℂ) (d : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (d-1),Polynomial.C (a j)*X^(j+1)

theorem formalHeadPoly_eval (a : ℕ→ℂ) (d : ℕ) (T : End) :
    aeval T (formalHeadPoly a d)=∑ j ∈ Finset.range (d-1),a j • T^(j+1) := by
  simp [formalHeadPoly,Algebra.algebraMap_eq_smul_one]

theorem formalHeadPoly_const (a : ℕ→ℂ) (d : ℕ) : (formalHeadPoly a d).coeff 0=0 := by
  simp [formalHeadPoly,finsetSum_coeff,coeff_C_mul_X_pow]

/-- A bound on the actual infinite evaluation relative to the finite stage.
`m` is the decreasing accumulator. Crucially the remainder is an absolute
operator-norm series, not just a formal identity. -/
theorem formal_series_approx (T U : End) (hT : ‖T‖≤1) (hU : ‖U‖≤1)
    (d : ℕ) (hd : 0< d) (hNil : U^d=0) (a : ℕ→ℂ) (B : ℕ→ℝ)
    (C e m ε : ℝ) (hC : 0≤ C) (he : 0< e) (hm : 0≤ m) (hε : 0≤ε)
    (hB : ∀ j,0≤ B j) (ha : ∀ j,‖a j‖≤ C*B j)
    (hglobal : ∀ j,B j*‖T^(j+1)‖≤ dyadic (j+3))
    (htail : ∀ j,d≤ j+1→B j*‖T^(j+1)‖≤ m*dyadic (j+3))
    (hclose : ‖T-U‖≤ε) (hhead : C*formalHeadWeight B d*ε≤ e/2) (hcm : C*m≤ e) :
    Summable (fun j=>‖a j • T^(j+1)‖) ∧
      ‖(∑' j,a j • T^(j+1))-aeval U (formalHeadPoly a d)‖≤ e := by
  let f : ℕ→End := fun j=> a j • T^(j+1)
  let g : ℕ→End := fun j=> a j • U^(j+1)
  have hmajor := formalMajorant_sum C
  have hf' (j : ℕ) : ‖f j‖≤ C*dyadic (j+3) :=
    (dominated_term_bound T B a C ha j).trans (mul_le_mul_of_nonneg_left (hglobal j) hC)
  have hfabs := hmajor.summable.of_nonneg_of_le (fun j=> norm_nonneg (f j)) hf'
  have hf : Summable f := Summable.of_norm_bounded hmajor.summable hf'
  have hgs (j : ℕ) (hj : d-1≤ j) : g j=0 := by
    have hle : d≤ j+1 := by omega
    change a j • U^(j+1)=0
    rw [pow_eq_zero_of_le hle hNil,smul_zero]
  have hg : HasSum g (∑ j ∈ Finset.range (d-1),g j) := by
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    exact hgs j (Nat.le_of_not_gt (fun h=> hj (Finset.mem_range.mpr h)))
  have hh : ‖(∑ j ∈ Finset.range (d-1),f j)-(∑ j ∈ Finset.range (d-1),g j)‖≤ e/2 := by
    rw [←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ Finset.range (d-1),‖f j-g j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (d-1), C*(((j+1:ℕ):ℝ)*B j)*ε := by
        apply Finset.sum_le_sum
        intro j _
        change ‖a j • T^(j+1)-a j • U^(j+1)‖≤_
        rw [←smul_sub,norm_smul]
        have hdiff := (contraction_power_difference T U hT hU (j+1)).trans
          (mul_le_mul_of_nonneg_left hclose (by positivity : 0≤((j+1:ℕ):ℝ)))
        calc
          _ ≤ (C*B j)*(((j+1:ℕ):ℝ)*ε) :=
            mul_le_mul (ha j) hdiff (norm_nonneg _) (mul_nonneg hC (hB j))
          _ = _ := by ring
      _ = C*formalHeadWeight B d*ε := by simp [formalHeadWeight,Finset.mul_sum,Finset.sum_mul]
      _ ≤ _ := hhead
  have ht' (j : ℕ) : ‖f (j+(d-1))‖≤(C*m)*dyadic (j+3) := by
    have h := dominated_term_bound T B a C ha (j+(d-1))
    have h' := htail (j+(d-1)) (by omega)
    calc
      _ ≤ C*(m*dyadic (j+(d-1)+3)) := h.trans (mul_le_mul_of_nonneg_left h' hC)
      _ ≤ (C*m)*dyadic (j+3) := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_left (formalDyadic_antitone (by omega)) (mul_nonneg hC hm)
  have htm := formalMajorant_sum (C*m)
  have htn := htm.summable.of_nonneg_of_le (fun j=> norm_nonneg (f (j+(d-1)))) ht'
  have htailnorm : ‖∑' j,f (j+(d-1))‖≤ e/4 := by
    calc
      _ ≤ ∑' j,‖f (j+(d-1))‖ := norm_tsum_le_tsum_norm htn
      _ ≤ ∑' j,(C*m)*dyadic (j+3) := htn.tsum_le_tsum ht' htm.summable
      _ = C*m/4 := htm.tsum_eq
      _ ≤ e/4 := by linarith
  have hsplit := hf.sum_add_tsum_nat_add (d-1)
  refine ⟨hfabs,?_⟩
  change ‖(∑' j,f j)-aeval U (formalHeadPoly a d)‖≤ e
  rw [←hsplit,formalHeadPoly_eval]
  change ‖(∑ j ∈ Finset.range (d-1),f j)+(∑' j,f (j+(d-1)))-
    (∑ j ∈ Finset.range (d-1),g j)‖≤ e
  rw [show (∑ j ∈ Finset.range (d-1),f j)+(∑' j,f (j+(d-1)))-
    (∑ j ∈ Finset.range (d-1),g j)=
    ((∑ j ∈ Finset.range (d-1),f j)-(∑ j ∈ Finset.range (d-1),g j))+
      (∑' j,f (j+(d-1))) by abel]
  exact (norm_add_le _ _).trans (by linarith)

end Series
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalSelectorCancellation.lean -/

/-! Singular-denominator cancellation on an actual companion matrix.
The algebra is carried out through polynomial evaluation to avoid treating
noncommutative matrices as a commutative ring. Crucially, the final right
side uses rawDiagonal, not rawSelector coefficients depending on η⁻¹.
Uncompiled source draft. -/
noncomputable section
open Polynomial
open scoped Matrix BigOperators
namespace PositiveInvariantSubspace.LJW

/-- Polynomial evaluation of a product commutes, even in a matrix algebra. -/
theorem jet_eval_commute {A : Type*} [Ring A] [Algebra ℂ A]
    (B : A) (p q : JetPoly) : Commute (aeval B p) (aeval B q) := by
  change aeval B p * aeval B q=aeval B q * aeval B p
  rw [←map_mul,←map_mul,mul_comm]

theorem jet_nilpotent_eval {A : Type*} [Ring A] [Algebra ℂ A]
    (B : A) (D : ℕ) (hB : B^D=0) (p : JetPoly) (hp : p.coeff 0=0) :
    (aeval B p)^D=0 := by
  obtain ⟨q,hq⟩ := Polynomial.X_dvd_iff.mpr hp
  rw [hq,map_mul,aeval_X,(show Commute B (aeval B q) from by simpa using jet_eval_commute B X q).mul_pow,hB,zero_mul]

/-- The raw geometric inverse works on ANY nilpotent argument with the
correct dimension, including θ(B). It is not restricted to a companion. -/
theorem rawGeomInverse_any {A : Type*} [Ring A] [Algebra ℂ A]
    (m d : ℕ) (hm : 2≤ m) (η : ℝ) (hη : 0<η) (B : A) (hB : B^(m*d)=0) :
    aeval B ((X^(m-1)+C ((η:ℂ)^m))*rawGeomInverse m d η)=1 := by
  let c : ℂ := (η:ℂ)^m
  have hc : c≠0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hη.ne')
  let u : JetPoly := -C c⁻¹*X^(m-1)
  have hpoly : (X^(m-1)+C c)*C c⁻¹=1-u := by
    dsimp [u]
    rw [add_mul,←map_mul,mul_inv_cancel₀ hc,map_one]
    ring
  have he : (X^(m-1)+C c)*rawGeomInverse m d η=1-u^(m*d) := by
    change (X^(m-1)+C c)*(C c⁻¹*∑ j ∈ Finset.range (m*d),u^j)=1-u^(m*d)
    rw [←mul_assoc,hpoly,mul_neg_geom_sum]
  have hu : aeval B (u^(m*d))=0 := by
    have hle : m*d≤(m-1)*(m*d) := by
      simpa using Nat.mul_le_mul_right (m*d) (show 1≤ m-1 by omega)
    have hn : B^((m-1)*(m*d))=0 := pow_eq_zero_of_le hle hB
    rw [show u^(m*d)=(-C c⁻¹)^(m*d)*X^((m-1)*(m*d)) by dsimp [u]; rw [mul_pow,←pow_mul]]
    simp [hn]
  change aeval B ((X^(m-1)+C c)*rawGeomInverse m d η)=1
  simp [he,hu]

theorem rawSelector_denominator_any {A : Type*} [Ring A] [Algebra ℂ A]
    (m d : ℕ) (hm : 2≤ m) (η : ℝ) (hη : 0<η) (B : A) (hB : B^(m*d)=0) :
    aeval B ((X^(m-1)+C ((η:ℂ)^m))*rawSelector m d η)=B^m := by
  have h := rawGeomInverse_any m d hm η hη B hB
  rw [rawSelector,show (X^(m-1)+C ((η:ℂ)^m))*(X^m*rawGeomInverse m d η)=
      X^m*((X^(m-1)+C ((η:ℂ)^m))*rawGeomInverse m d η) by ring,map_mul,h]
  simp

/-- Division by z is legitimate on the branch correction. `v` and `L` are
explicit polynomials, so their coefficients can later be bounded on jets. -/
def branchUnit (θ : JetPoly) : JetPoly := θ.divX

def branchCorrection (m : ℕ) (θ : JetPoly) : JetPoly := ((branchUnit θ)^(m-1)-1).divX

theorem branchUnit_spec (θ : JetPoly) (hθ : θ.coeff 0=0) : θ=X*branchUnit θ := by
  have h := X_mul_divX_add θ
  simpa [branchUnit,hθ] using h.symm

theorem branchCorrection_spec (m : ℕ) (θ : JetPoly) (hθ : θ.coeff 1^(m-1)=1) :
    (branchUnit θ)^(m-1)=1+X*branchCorrection m θ := by
  have h0 : ((branchUnit θ)^(m-1)-1).coeff 0=0 := by
    change constantCoeff ((branchUnit θ)^(m-1)-1)=0
    simp [map_sub,map_pow,branchUnit,hθ]
  have h := X_mul_divX_add ((branchUnit θ)^(m-1)-1)
  have he : X*branchCorrection m θ=(branchUnit θ)^(m-1)-1 := by
    simpa [branchCorrection,h0] using h
  rw [he]; ring

/-- Geometric inverse with a nilpotent polynomial factor. -/
def stableGeom (d : ℕ) (x L : JetPoly) : JetPoly :=
  ∑ i ∈ Finset.range d,(-x*L)^i

theorem stableGeom_eval {A : Type*} [Ring A] [Algebra ℂ A]
    (B : A) (d : ℕ) (x L : JetPoly) (hx : (aeval B x)^d=0) :
    aeval B ((1+x*L)*stableGeom d x L)=1 := by
  have h : (1+x*L)*stableGeom d x L=1-(-x*L)^d := by
    unfold stableGeom
    convert mul_neg_geom_sum (-x*L) d using 2 <;> ring
  have hp : aeval B ((-x*L)^d)=0 := by
    rw [show (-x*L)^d=(-1:JetPoly)^d*x^d*L^d by rw [←neg_one_mul,mul_pow,mul_pow]]
    simp only [map_mul,map_pow,hx,mul_zero,zero_mul]
  rw [h,map_sub,hp,sub_zero,map_one]

/-- Algebraic cancellation lemma, with x a polynomial that already realizes
the commuting diagonal. This lemma's hypotheses are identities proved on
the real companion; none are transitivity or Split hypotheses. -/
theorem selector_cancellation_eval {A : Type*} [Ring A] [Algebra ℂ A]
    (B : A) (m d : ℕ) (hm : 2≤ m) (η : ℝ) (hη : 0<η)
    (hB : B^(m*d)=0) (x θ : JetPoly) (hx : (aeval B x)^d=0)
    (hcomp : aeval B (X^m : JetPoly)=aeval B (x*(X^(m-1)+C ((η:ℂ)^m))))
    (hθ0 : θ.coeff 0=0) (hθ1 : θ.coeff 1^(m-1)=1) :
    aeval B ((rawSelector m d η).comp θ)=
      aeval B (x*(branchUnit θ)^m*stableGeom d x (branchCorrection m θ)) := by
  let v := branchUnit θ
  let L := branchCorrection m θ
  let den := X^(m-1)+C ((η:ℂ)^m)
  let denθ := θ^(m-1)+C ((η:ℂ)^m)
  let Q := 1+x*L
  let G := stableGeom d x L
  let Y := x*v^m*G
  have hθ : θ=X*v := branchUnit_spec θ hθ0
  have hv : v^(m-1)=1+X*L := branchCorrection_spec m θ hθ1
  have hn : m-1+1=m := by omega
  have hfactor : denθ=den+X^m*L := by
    dsimp [denθ,den]
    rw [hθ,mul_pow,hv,show (X^m : JetPoly)=X^(m-1)*X by rw [←pow_succ,hn]]
    ring
  have hfactor' : aeval B denθ=aeval B (den*Q) := by
    rw [hfactor,show den*Q=den+(x*den)*L by dsimp [Q]; ring]
    rw [map_add (aeval B) den (X^m*L),map_add (aeval B) den (x*den*L),map_mul (aeval B) (X^m) L,map_mul (aeval B) (x*den) L]
    rw [show aeval B (x*den)=aeval B (X^m : JetPoly) from hcomp.symm]
  have hG : aeval B (Q*G)=1 := stableGeom_eval B d x L hx
  have hY : aeval B (denθ*Y)=aeval B (θ^m) := by
    rw [map_mul,hfactor',←map_mul,show (den*Q)*Y=(x*den)*v^m*(Q*G) by dsimp [Y]; ring]
    rw [map_mul,hG,mul_one,map_mul,show aeval B (x*den)=aeval B (X^m : JetPoly) from hcomp.symm,←map_mul]
    rw [hθ,mul_pow]
  let Cθ := aeval B θ
  have hC : Cθ^(m*d)=0 := jet_nilpotent_eval B (m*d) hB θ hθ0
  have hden : denθ=den.comp θ := by simp [denθ,den,add_comp,pow_comp,C_comp,X_comp]
  have hH : aeval B (denθ*(rawSelector m d η).comp θ)=aeval B (θ^m) := by
    rw [hden,←mul_comp,aeval_comp,rawSelector_denominator_any m d hm η hη Cθ hC,map_pow]
  let inv := (rawGeomInverse m d η).comp θ
  have hi : aeval B (inv*denθ)=1 := by
    unfold inv
    rw [hden,mul_comm,←mul_comp,aeval_comp]
    exact rawGeomInverse_any m d hm η hη Cθ hC
  have hh := hH.trans hY.symm
  have hh' := congrArg (fun z : A=> aeval B inv*z) hh
  simp only [map_mul,mul_assoc] at hi hh'
  rw [←mul_assoc,hi,one_mul,←mul_assoc,hi,one_mul] at hh'
  exact hh'

/-- Actual companion instance. The final expression contains no negative
powers of η anywhere: η only enters through the entries of rawCompanion. -/
theorem rawCompanion_branch_cancel {m d : ℕ} (hm : 2≤ m) (hd : d≤ m)
    (t : SquareMatrix d) (ht : t^d=0) (η : ℝ) (hη : 0<η)
    (θ : JetPoly) (hθ0 : θ.coeff 0=0) (hθ1 : θ.coeff 1^(m-1)=1) :
    let B := rawCompanion m t η
    let D := rawDiagonal m t
    let v := aeval B (branchUnit θ)
    let L := aeval B (branchCorrection m θ)
    aeval B ((rawSelector m d η).comp θ)=
      D*v^m*(∑ i ∈ Finset.range d,(-D*L)^i) := by
  dsimp only
  let B := rawCompanion m t η
  let x := rawSelector m d η
  have hx : aeval B x=rawDiagonal m t := (rawSelector_spec hm hd t ht η hη).2
  have hxn : (aeval B x)^d=0 := by rw [hx,rawDiagonal_nilpotent t ht]
  have he : aeval B (X^m : JetPoly)=aeval B (x*(X^(m-1)+C ((η:ℂ)^m))) := by
    rw [map_mul, hx, map_add, aeval_C, Algebra.algebraMap_eq_smul_one, map_pow, map_pow, aeval_X]
    exact (rawCompanion_identity hm t η).2
  have h := selector_cancellation_eval B m d hm η hη (rawCompanion_nilpotent hm t ht η) x θ hxn he hθ0 hθ1
  simpa [stableGeom,hx] using h

/-- The old block is annihilated by the branch selector; m≥ d is used here. -/
theorem oldBlock_branch_zero {m d : ℕ} (hm : 2≤ m) (hd : d≤ m)
    (t : SquareMatrix d) (ht : t^d=0) (η : ℝ) (θ : JetPoly) (hθ0 : θ.coeff 0=0) :
    aeval t ((rawSelector m d η).comp θ)=0 := by
  have hnil := jet_nilpotent_eval t d ht θ hθ0
  have hpow : (aeval t θ)^m=0 := pow_eq_zero_of_le hd hnil
  rw [aeval_comp,rawSelector,map_mul,map_pow,aeval_X,hpow,zero_mul]

/-- For m=1 modulo k, all k root branches satisfy the cancellation
hypothesis. In particular the result is simultaneous, not just one branch. -/
theorem branch_root_correction {k m : ℕ} (hk : 0< k) (hmk : k∣m-1)
    (c b : JetPoly) (hc0 : c.coeff 0=0) (hc1 : c.coeff 1=1)
    (hb0 : b.coeff 0=0) (hb1 : b.coeff 1=1) (ω : ℂ) (hω : ω^k=1) :
    (jetBranch c b ω).coeff 0=0 ∧ (jetBranch c b ω).coeff 1^(m-1)=1 := by
  have h := jetBranch_linear c b hc0 hc1 hb0 hb1 ω
  refine ⟨h.1,?_⟩
  obtain ⟨s,hs⟩ := hmk
  rw [h.2,hs,pow_mul,hω,one_pow]

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: PowerTowerCommon.lean -/

/-! Common compatibility of the actually constructed finite-exponent
operators. The comparison is made in the actual probability L¹ space;
no separate existence argument for each p can establish this identity.
Uncompiled proof-body source. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace PositiveInvariantSubspace.LJW

/-- The usual inclusion into L¹, acting on the underlying a.e. class. -/
def intoOneLinear (p : Exponent) : L p →ₗ[ℂ] L oneExp where
  toFun x := ⟨x.val,Lp.antitone p.property x.property⟩
  map_add' x y := by apply Subtype.ext; rfl
  map_smul' c x := by apply Subtype.ext; rfl

@[simp] theorem intoOneLinear_ae (p : Exponent) (x : L p) :
    ⇑(intoOneLinear p x)=ᵐ[lebesgue] ⇑x := by
  rfl

theorem intoOneLinear_bound (p : Exponent) (x : L p) : ‖intoOneLinear p x‖≤‖x‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top x)
  rw [eLpNorm_congr_ae (intoOneLinear_ae p x)]
  first | exact eLpNorm_le_eLpNorm_of_exponent_le p.property
        | exact eLpNorm_le_eLpNorm_of_exponent_le p.property (Lp.aestronglyMeasurable x)

def intoOne (p : Exponent) : L p →L[ℂ] L oneExp :=
  (intoOneLinear p).mkContinuous 1 (fun x=> by simpa using intoOneLinear_bound p x)

@[simp] theorem intoOne_ae (p : Exponent) (x : L p) :
    ⇑(intoOne p x)=ᵐ[lebesgue] ⇑x := intoOneLinear_ae p x

theorem intoOne_injective (p : Exponent) : Function.Injective (intoOne p) := by
  intro x y h
  apply Lp.ext
  exact (intoOne_ae p x).symm.trans ((show ⇑(intoOne p x)=ᵐ[lebesgue] ⇑(intoOne p y) by rw [h]).trans (intoOne_ae p y))

theorem intoOne_realize (g : CellLayout) (p : Exponent) (n : ℕ) (v : RawVec g n) :
    intoOne p (rawRealize g p n v)=rawRealize g oneExp n v := by
  apply Lp.ext
  exact (intoOne_ae p _).trans (rawRealize_compatible g p oneExp n v)

/-- Compare operators on the dense actual tail and extend by continuity.
This proves an equality on all vectors, not merely step vectors. -/
theorem intoOne_rawHat (g : CellLayout) (p : Exponent) (hp : p.val≠⊤) (n : ℕ)
    (A : RawMatrix g n) (x : L p) :
    intoOne p (rawHat g p hp n A x)=rawHat g oneExp (by norm_num [oneExp]) n A (intoOne p x) := by
  apply (rawTail_dense g p hp n).induction (P:=fun y=> intoOne p (rawHat g p hp n A y)=
    rawHat g oneExp (by norm_num [oneExp]) n A (intoOne p y)) _
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro y hy
  obtain ⟨k,v,rfl⟩ := Set.mem_iUnion.mp hy
  rw [rawHat_spec g p hp n A k v,intoOne_realize,intoOne_realize,
    rawHat_spec g oneExp (by norm_num [oneExp]) n A k v]

variable (N : ℕ) (hN : 0< N)

/-- The common L¹ operator and all its finite-p realizations agree on the
entire finite-p domain. Both directions use the same finite matrices. -/
theorem intoOne_powerLimit (p : Exponent) (hp : p.val≠⊤) (b : Bool) (x : L p) :
    intoOne p (powerLimit N hN p hp b x)=
      powerLimit N hN oneExp (by norm_num [oneExp]) b (intoOne p x) := by
  have hself (y : L oneExp) : intoOne oneExp y=y := Lp.ext (intoOne_ae oneExp y)
  rw [← hself (powerLimit N hN oneExp (by norm_num [oneExp]) b (intoOne p x))]
  apply compatible_limits (intoOne p) (intoOne oneExp)
    (powerStageOp N hN p hp b) (powerStageOp N hN oneExp (by norm_num [oneExp]) b)
    (powerLimit N hN p hp b) (powerLimit N hN oneExp (by norm_num [oneExp]) b)
    (powerLimit_tendsto N hN p hp b) (powerLimit_tendsto N hN oneExp (by norm_num [oneExp]) b) x (intoOne p x)
  intro n
  have he := intoOne_rawHat (powerCellLayout N hN) p hp n (powerStageMatrix N hN b n) x
  rw [hself]
  exact he

/-- Compatibility at any two finite exponents, including non-reflexive p=1. -/
theorem powerLimit_compatible_finite (p q : Exponent) (hp : p.val≠⊤) (hq : q.val≠⊤)
    (b : Bool) (x : L p) (y : L q) (hxy : ⇑x=ᵐ[lebesgue] ⇑y) :
    ⇑(powerLimit N hN p hp b x)=ᵐ[lebesgue] ⇑(powerLimit N hN q hq b y) := by
  have h : intoOne p x=intoOne q y := Lp.ext ((intoOne_ae p x).trans (hxy.trans (intoOne_ae q y).symm))
  have he : intoOne p (powerLimit N hN p hp b x)=intoOne q (powerLimit N hN q hq b y) := by
    rw [intoOne_powerLimit,intoOne_powerLimit,h]
  exact (intoOne_ae p _).symm.trans ((show ⇑(intoOne p (powerLimit N hN p hp b x))=ᵐ[lebesgue]
    ⇑(intoOne q (powerLimit N hN q hq b y)) by rw [he]).trans (intoOne_ae q _))

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalJetReach.lean -/

/-! Exact nonlinear sampled observations and the uniform Reach estimate
on actual matrices. All coefficients of u^ℓ are controlled below a finite
cutoff. There is no scalar radius-of-convergence premise. Source draft. -/
noncomputable section
open Polynomial
open scoped Matrix BigOperators
namespace PositiveInvariantSubspace.LJW

/-- Uniform bound on coefficients of a truncated power, by a finite convolution
induction rather than an analytic Cauchy estimate. -/
theorem jetCoeff_pow_bound (D : ℕ) (hD : 0< D) (V : ℝ) (hV : 1≤ V)
    (u : JetPoly) (hu : ∀ j< D,‖u.coeff j‖≤ V) (l j : ℕ) (hj : j< D) :
    ‖(u^l).coeff j‖≤((D:ℝ)*V)^l := by
  induction l generalizing j with
  | zero=> by_cases h : j=0 <;> simp [h,coeff_one]
  | succ l ih=>
    rw [pow_succ,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (u^l).coeff a * u.coeff b)]
    calc
      _≤∑ i ∈ Finset.range (j+1),‖(u^l).coeff i*u.coeff (j-i)‖ := norm_sum_le _ _
      _≤∑ _i ∈ Finset.range (j+1),((D:ℝ)*V)^l*V := by
        apply Finset.sum_le_sum
        intro i hi
        have hji : i≤ j := by have := Finset.mem_range.mp hi; omega
        rw [norm_mul]
        exact mul_le_mul (ih i (hji.trans_lt hj)) (hu _ (by omega)) (norm_nonneg _) (by positivity)
      _=(j+1:ℕ)*(((D:ℝ)*V)^l*V) := by simp
      _≤_ := by
        have hcast : ((j+1:ℕ):ℝ)≤ D := by exact_mod_cast (Nat.succ_le_iff.mpr hj)
        rw [pow_succ]
        calc
          _≤(D:ℝ)*(((D:ℝ)*V)^l*V) := mul_le_mul_of_nonneg_right hcast (by positivity)
          _=_ := by ring

/-- Coefficients of the triangular correction in a^ℓ, with n=kℓ. -/
def actualJetCorrectionCoeff (D k : ℕ) (u : JetPoly) (n j : Fin D) : ℂ :=
  (u^(n.val/k)).coeff (j.val-n.val)

theorem actualJetCorrectionCoeff_bound (D k : ℕ) (hD : 0< D) (V : ℝ) (hV : 1≤ V)
    (u : JetPoly) (hu : ∀ j< D,‖u.coeff j‖≤ V) (n j : Fin D) :
    ‖actualJetCorrectionCoeff D k u n j‖≤((D:ℝ)*V)^D := by
  have hbase : 1≤(D:ℝ)*V := by
    have hd : (1:ℝ)≤ D := by exact_mod_cast hD
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hV)]
  exact (jetCoeff_pow_bound D hD V hV u hu (n.val/k) (j.val-n.val) (by omega)).trans
    (pow_le_pow_right₀ hbase ((Nat.div_le_self _ _).trans n.isLt.le))

/-- The observation of a matrix polynomial is the actual finite sum of the
observations of all its powers. The constant term is also included. -/
theorem rawPair_arrayEval {D : ℕ} (w : Fin D→ℝ) (A : SquareMatrix D)
    (a : Fin D→ℂ) (v y : Fin D→ℂ) :
    rawPair w (arrayEval A a *ᵥ v) y=∑ j : Fin D,a j*rawPair w (A^j.val *ᵥ v) y := by
  classical
  unfold arrayEval rawPair
  simp only [Matrix.sum_mulVec,Matrix.smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _; ring

/-- Identity for a scaled nilpotent matrix and a normalized nonlinear jet.
This is the missing connection between the earlier numerical upper-triangular
correction and the actual evaluation of a(T). -/
theorem actual_nonlinear_sample {D : ℕ} (A : SquareMatrix D) (hA : A^D=0)
    (w : Fin D→ℝ) (v y : Fin D→ℂ) (R : ℝ) (hR : 0< R)
    (k : ℕ) (hk : 0< k) (u : JetPoly) (hu0 : u.coeff 0=1)
    (n : Fin D) (hn : k∣n.val) :
    let Z : Fin D→ℂ := fun j=> rawPair w (A^j.val *ᵥ v) y
    let P := ((R⁻¹:ℝ):ℂ) • A
    (R:ℂ)^n.val*rawPair w ((aeval P (X^k*u))^(n.val/k) *ᵥ v) y =
      Z n+jetCorrection R (actualJetCorrectionCoeff D k u) Z n := by
  classical
  dsimp only
  let Z : Fin D→ℂ := fun j=> rawPair w (A^j.val *ᵥ v) y
  let P := ((R⁻¹:ℝ):ℂ) • A
  let l := n.val/k
  have hkl : k*l=n.val := by dsimp [l]; rw [Nat.mul_comm,Nat.div_mul_cancel hn]
  have hP : P^D=0 := by unfold P; rw [matrix_smul_power,hA,smul_zero]
  have hp : (X^k*u)^l=X^n.val*u^l := by rw [mul_pow,←pow_mul,hkl]
  have hc0 : (u^l).coeff 0=1 := by
    change constantCoeff (u^l)=1
    simp [map_pow,show constantCoeff u=1 from hu0]
  have hR0 : (R:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hR.ne'
  change (R:ℂ)^n.val*rawPair w ((aeval P (X^k*u))^l *ᵥ v) y = _
  rw [←map_pow,hp,←arrayEval_trunc P hP,rawPair_arrayEval,Finset.mul_sum]
  have hterm (j : Fin D) : (R:ℂ)^n.val*((X^n.val*u^l).coeff j.val*
        rawPair w (P^j.val *ᵥ v) y)=
      (if j=n then Z n else 0)+
      (if n.val< j.val then actualJetCorrectionCoeff D k u n j*((1/R^(j.val-n.val):ℝ):ℂ)*Z j else 0) := by
    rw [coeff_X_pow_mul']
    by_cases hnj : n.val≤ j.val
    · rw [if_pos hnj]
      have hRsc : (R:ℂ)^n.val * (((R⁻¹:ℝ):ℂ)^j.val) = ((1/R^(j.val-n.val):ℝ):ℂ) := by
        push_cast
        rw [show j.val=n.val+(j.val-n.val) by omega,pow_add,inv_pow,inv_pow]
        field_simp [hR0]
        rw [Nat.add_sub_cancel_left]
      have hs : rawPair w (P^j.val *ᵥ v) y=(((R⁻¹:ℝ):ℂ)^j.val)*Z j := by
        unfold P
        rw [matrix_smul_power,Matrix.smul_mulVec,rawPair_smul_left]
      rw [hs]
      by_cases hje : j=n
      · subst j
        simp only [if_pos rfl,lt_irrefl,if_false,Nat.sub_self,hc0,one_mul,add_zero]
        calc
          _=((R:ℂ)^n.val*(((R⁻¹:ℝ):ℂ)^n.val))*Z n := by ring
          _=_ := by rw [hRsc]; simp
      · have hlt : n.val< j.val := by have hne : j.val≠n.val:=fun he=> hje (Fin.ext he); omega
        rw [if_neg hje,if_pos hlt,zero_add]
        calc
          _=(u^l).coeff (j.val-n.val)*((R:ℂ)^n.val*(((R⁻¹:ℝ):ℂ)^j.val))*Z j := by ring
          _=_ := by rw [hRsc]; rfl
    · have hje : j≠n := by intro he; subst j; exact hnj le_rfl
      have hlt : ¬n.val< j.val := fun he=> hnj he.le
      simp [hnj,hje,hlt]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  have hfirst : (∑ j : Fin D,if j=n then Z n else 0)=Z n := by simp
  rw [hfirst]
  rfl

/-- Combine the actual nonlinear identity with the two full-window bounds.
No compressed rank or assumption that the unretained observations vanish. -/
theorem actual_jet_reach_from_window {D K : ℕ} (hD : 0< D)
    (A : SquareMatrix D) (hA : A^D=0) (w : Fin D→ℝ) (v y : Fin D→ℂ)
    (k L : ℕ) (hk : 0< k) (R V M H : ℝ) (hR : 1≤ R) (hV : 1≤ V)
    (hM : 0< M) (hH : 0< H) (u : JetPoly) (hu0 : u.coeff 0=1)
    (hu : ∀ j< D,‖u.coeff j‖≤ V)
    (hlo : H*M/2≤ coeffL1 (sampledCoeff k L (fun j : Fin D=> rawPair w (A^j.val *ᵥ v) y)))
    (hhi : coeffL1 (highCoeff L (fun j : Fin D=> rawPair w (A^j.val *ᵥ v) y))≤ H*((K:ℝ)+1/2)*M)
    (hbudget : 4*(D:ℝ)*(((D:ℝ)*V)^D)*((K:ℝ)+1/2)≤ R) :
    ∃ n : Fin D, k∣n.val ∧ L≤ n.val ∧
      H*M/(4*(D:ℝ)*R^(D-1))≤
        ‖rawPair w ((aeval (((R⁻¹:ℝ):ℂ) • A) (X^k*u))^(n.val/k) *ᵥ v) y‖ := by
  let Z : Fin D→ℂ := fun j=> rawPair w (A^j.val *ᵥ v) y
  let C : ℝ := ((D:ℝ)*V)^D
  let c := actualJetCorrectionCoeff D k u
  let Z' := fun n : Fin D=> Z n+jetCorrection R c Z n
  have hRp : 0< R := zero_lt_one.trans_le hR
  have hc : ∀ n j,‖c n j‖≤ C := actualJetCorrectionCoeff_bound D k hD V hV u hu
  have hm : H*M/4≤ coeffL1 (sampledCoeff k L Z') :=
    jet_samples_quarter (K:=K) k L R C H M hR (by positivity) hH.le hM.le c hc Z hlo hhi hbudget
  obtain ⟨n,hn,hL,hmn⟩ := retained_large hD k L Z' (H*M/4) (by positivity) hm
  have he := actual_nonlinear_sample A hA w v y R hRp k hk u hu0 n hn
  have he' : ‖Z' n‖=R^n.val*‖rawPair w ((aeval (((R⁻¹:ℝ):ℂ) • A) (X^k*u))^(n.val/k) *ᵥ v) y‖ := by
    rw [show Z' n=(R:ℂ)^n.val*rawPair w ((aeval (((R⁻¹:ℝ):ℂ) • A) (X^k*u))^(n.val/k) *ᵥ v) y from he.symm,
      norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hRp.le]
  rw [he'] at hmn
  have hd : 0<(D:ℝ) := by exact_mod_cast hD
  have hp : R^n.val≤ R^(D-1) := pow_le_pow_right₀ hR (by have := n.isLt; omega)
  refine ⟨n,hn,hL,?_⟩
  let b := ‖rawPair w ((aeval (((R⁻¹:ℝ):ℂ) • A) (X^k*u))^(n.val/k) *ᵥ v) y‖
  have hb : 0≤ b := norm_nonneg _
  have hden : 0< R^(D-1) := pow_pos hRp _
  calc
    H*M/(4*(D:ℝ)*R^(D-1))=(H*M/4/(D:ℝ))/R^(D-1) := by ring
    _≤(R^n.val*b)/R^(D-1) := div_le_div_of_nonneg_right hmn hden.le
    _≤(R^(D-1)*b)/R^(D-1) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hp hb) hden.le
    _=b := by field_simp

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalSelectorLimit.lean -/

/-! Exact endpoint of the stable nonlinear selector at η=0.  Even though the
stable expression can be nonzero on the other companion copies, multiplication
by a(B₀) kills them. This is proved by a corner module action, not by asserting
that the selector itself converges to a projection. Uncompiled proof scripts. -/
noncomputable section
open Polynomial
open scoped Matrix BigOperators
namespace PositiveInvariantSubspace.LJW

section CornerAction
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A right action on all matrices in one corner is a multiplicative
restriction, even for polynomial terms with nonzero constant coefficient. -/
def CornerRight (e : ι↪κ) (Y : Matrix κ κ ℂ) (y : Matrix ι ι ℂ) : Prop :=
  ∀ A : Matrix ι ι ℂ,paddedMatrix e A*Y=paddedMatrix e (A*y)

theorem cornerRight_padded (e : ι↪κ) (y : Matrix ι ι ℂ) : CornerRight e (paddedMatrix e y) y :=
  fun A=>(paddedMatrix_mul e A y).symm

theorem CornerRight.one (e : ι↪κ) : CornerRight e (1 : Matrix κ κ ℂ) (1 : Matrix ι ι ℂ) := by
  intro A; simp

theorem CornerRight.add {e : ι↪κ} {Y Z : Matrix κ κ ℂ} {y z : Matrix ι ι ℂ}
    (hY : CornerRight e Y y) (hZ : CornerRight e Z z) : CornerRight e (Y+Z) (y+z) := by
  intro A
  rw [mul_add,hY A,hZ A,←paddedMatrix_add,mul_add]

theorem CornerRight.mul {e : ι↪κ} {Y Z : Matrix κ κ ℂ} {y z : Matrix ι ι ℂ}
    (hY : CornerRight e Y y) (hZ : CornerRight e Z z) : CornerRight e (Y*Z) (y*z) := by
  intro A
  rw [←mul_assoc,hY A,hZ (A*y),mul_assoc]

theorem CornerRight.smul {e : ι↪κ} {Y : Matrix κ κ ℂ} {y : Matrix ι ι ℂ}
    (hY : CornerRight e Y y) (c : ℂ) : CornerRight e (c • Y) (c • y) := by
  intro A
  rw [Matrix.mul_smul,hY A,←paddedMatrix_smul,Matrix.mul_smul]

theorem CornerRight.neg {e : ι↪κ} {Y : Matrix κ κ ℂ} {y : Matrix ι ι ℂ}
    (hY : CornerRight e Y y) : CornerRight e (-Y) (-y) := by
  intro A
  rw [mul_neg,hY A,←paddedMatrix_neg,mul_neg]

theorem CornerRight.pow {e : ι↪κ} {Y : Matrix κ κ ℂ} {y : Matrix ι ι ℂ}
    (hY : CornerRight e Y y) (n : ℕ) : CornerRight e (Y^n) (y^n) := by
  induction n with
  | zero => simpa using CornerRight.one e
  | succ n ih => simpa only [pow_succ] using ih.mul hY

theorem CornerRight.sum {α : Type*} (s : Finset α) {e : ι↪κ}
    (Y : α→Matrix κ κ ℂ) (y : α→Matrix ι ι ℂ)
    (h : ∀ i∈s,CornerRight e (Y i) (y i)) : CornerRight e (∑ i ∈ s,Y i) (∑ i ∈ s,y i) := by
  classical
  intro A
  rw [Finset.mul_sum,Finset.mul_sum,paddedMatrix_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact h i hi A

theorem CornerRight.aeval {e : ι↪κ} {Y : Matrix κ κ ℂ} {y : Matrix ι ι ℂ}
    (hY : CornerRight e Y y) (p : JetPoly) : CornerRight e (aeval Y p) (aeval y p) := by
  rw [matrix_aeval_support,matrix_aeval_support]
  exact CornerRight.sum _ _ _ (fun i _=>(hY.pow i).smul (p.coeff i))

end CornerAction

/-- Stable, η-regular expression at a raw companion. The only occurrence
of the small parameter is in the ordinary matrix entries of B. -/
def stableBranchValue {m d : ℕ} (t : SquareMatrix d) (η : ℝ) (θ : JetPoly) : CompanionMatrix m d :=
  let B := rawCompanion m t η
  let D := rawDiagonal m t
  let v := aeval B (branchUnit θ)
  let L := aeval B (branchCorrection m θ)
  D*v^m*(∑ i ∈ Finset.range d,(-D*L)^i)

theorem stableBranchValue_correct {m d : ℕ} (hm : 2≤ m) (hd : d≤ m)
    (t : SquareMatrix d) (ht : t^d=0) (η : ℝ) (hη : 0<η) (θ : JetPoly)
    (hθ0 : θ.coeff 0=0) (hθ1 : θ.coeff 1^(m-1)=1) :
    aeval (rawCompanion m t η) ((rawSelector m d η).comp θ)=stableBranchValue (m:=m) t η θ :=
  rawCompanion_branch_cancel hm hd t ht η hη θ hθ0 hθ1

/-- At zero coupling the restriction of the stable branch to copy zero is
exactly θ(t). The other copies need not vanish. -/
theorem stableBranch_zero_corner {m d : ℕ} (hm : 0< m) (t : SquareMatrix d) (ht : t^d=0)
    (θ : JetPoly) (hθ0 : θ.coeff 0=0) (hθ1 : θ.coeff 1^(m-1)=1) :
    CornerRight (zeroCopy hm) (stableBranchValue (m:=m) t 0 θ) (aeval t θ) := by
  let e := zeroCopy (d:=d) hm
  let B := rawCompanion m t 0
  let D := rawDiagonal m t
  let v := branchUnit θ
  let L := branchCorrection m θ
  have hB : B=paddedMatrix e t := by
    have h := orderedCompanion_zero hm t
    change transported (companionOrder m d) B=paddedMatrix (e.trans (companionOrder m d).toEmbedding) t at h
    rw [←transported_paddedMatrix] at h
    ext i j
    have hh := congrFun (congrFun h (companionOrder m d i)) (companionOrder m d j)
    simpa only [transported_apply] using hh
  have hD : CornerRight e D t := fun A=> zeroCopy_mul_diagonal hm A t
  have hCornerB : CornerRight e B t := by rw [hB]; exact cornerRight_padded e t
  have hv := hCornerB.aeval v
  have hL := hCornerB.aeval L
  have hG := CornerRight.sum (Finset.range d)
    (fun i=>(-D*aeval B L)^i) (fun i=>(-t*aeval t L)^i)
    (fun i _=>(hD.neg.mul hL).pow i)
  have hY := (hD.mul (hv.pow m)).mul hG
  have he : t*(aeval t v)^m*(∑ i ∈ Finset.range d,(-t*aeval t L)^i)=aeval t θ := by
    have hg : aeval t ((1+X*L)*stableGeom d X L)=1 := stableGeom_eval t d X L (by simpa using ht)
    have htheta : θ=X*v := branchUnit_spec θ hθ0
    have hvL : v^(m-1)=1+X*L := branchCorrection_spec m θ hθ1
    calc
      _=aeval t (X*v^m*stableGeom d X L) := by simp [stableGeom]
      _=aeval t ((X*v)*((1+X*L)*stableGeom d X L)) := by
        congr 1
        have hp : v^m=v^(m-1)*v := by
          rw [←pow_succ,show m-1+1=m by omega]
        rw [hp,hvL]
        ring
      _=aeval t θ := by rw [map_mul,hg,mul_one,←htheta]
  rw [he] at hY
  exact hY

/-- Averaging is stable because every branch has the same restriction after
application of a. The leftmost factor is the actual a(B₀), not a projection
inserted into the expression as an extra hypothesis. -/
def stableAveragePatch {m d : ℕ} (k : ℕ) (ζ : ℂ) (t : SquareMatrix d)
    (η : ℝ) (a c b : JetPoly) : CompanionMatrix m d :=
  aeval (rawCompanion m t η) a * (((k:ℂ)⁻¹) •
    ∑ i ∈ Finset.range k,aeval (stableBranchValue (m:=m) t η (jetBranch c b (ζ^i))) a)

theorem stableAveragePatch_zero {m d D k : ℕ} (hm : 0< m) (hk : 0< k) (hmk : k∣m-1)
    (hD : d≤ D) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k) (t : SquareMatrix d) (ht : t^d=0)
    (a c b : JetPoly) (ha0 : a.coeff 0=0) (hc0 : c.coeff 0=0) (hc1 : c.coeff 1=1)
    (hb0 : b.coeff 0=0) (hb1 : b.coeff 1=1) (hcb : JetEq D (c.comp b) X)
    (ha : JetEq D (c^k) a) :
    stableAveragePatch (m:=m) k ζ t 0 a c b=paddedMatrix (zeroCopy hm) ((aeval t a)^2) := by
  let e := zeroCopy (d:=d) hm
  let B := rawCompanion m t 0
  have hB : B=paddedMatrix e t := by
    have h := orderedCompanion_zero hm t
    change transported (companionOrder m d) B=paddedMatrix (e.trans (companionOrder m d).toEmbedding) t at h
    rw [←transported_paddedMatrix] at h
    ext i j
    simpa only [transported_apply] using congrFun (congrFun h (companionOrder m d i)) (companionOrder m d j)
  have hBa : aeval B a=paddedMatrix e (aeval t a) := by rw [hB,←paddedMatrix_aeval e t a ha0]
  have hnilD : t^D=0 := pow_eq_zero_of_le hD ht
  have hpart (i : ℕ) : CornerRight e (aeval (stableBranchValue (m:=m) t 0 (jetBranch c b (ζ^i))) a) (aeval t a) := by
    have hω : (ζ^i)^k=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
    obtain ⟨hθ0,hθ1⟩ := branch_root_correction hk hmk c b hc0 hc1 hb0 hb1 _ hω
    have h := (stableBranch_zero_corner hm t ht _ hθ0 hθ1).aeval a
    have he := (jetBranch_preserves c b a hc0 hb0 hcb ha _ hω).eval t hnilD
    rw [aeval_comp] at he
    rw [he] at h
    exact h
  have hsum := CornerRight.sum (Finset.range k) _ (fun _=> aeval t a) (fun i _=> hpart i)
  have hnorm := hsum.smul ((k:ℂ)⁻¹)
  have hkn : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
  have he : ((k:ℂ)⁻¹) • (∑ _i ∈ Finset.range k, aeval t a)=aeval t a := by
    rw [Finset.sum_const,Finset.card_range,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,inv_mul_cancel₀ hkn,one_smul]
  rw [he] at hnorm
  unfold stableAveragePatch
  rw [hBa,hnorm (aeval t a),pow_two]

/-- At every positive coupling this same stable expression is the actual
polynomial patch in a(B). In conjunction with the preceding theorem this
identifies both endpoints of the uniform-continuity argument. -/
theorem stableAveragePatch_positive {m d D k : ℕ} (hm : 2≤ m) (hd : d≤ m) (hk : 0< k)
    (hmk : k∣m-1) (hD : m*d≤ D) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k)
    (t : SquareMatrix d) (ht : t^d=0) (η : ℝ) (hη : 0<η)
    (a c b : JetPoly) (hc0 : c.coeff 0=0) (hc1 : c.coeff 1=1)
    (hb0 : b.coeff 0=0) (hb1 : b.coeff 1=1) (ha : JetEq D (c^k) a) :
    stableAveragePatch (m:=m) k ζ t η a c b=
      aeval (aeval (rawCompanion m t η) a) (X*nonlinearTraceRep D k a b (rawSelector m d η)) := by
  let B := rawCompanion m t η
  let h := rawSelector m d η
  have hnil : B^D=0 := pow_eq_zero_of_le hD (rawCompanion_nilpotent hm t ht η)
  have hpart (i : ℕ) : aeval (stableBranchValue (m:=m) t η (jetBranch c b (ζ^i))) a=
      aeval B (a.comp (h.comp (jetBranch c b (ζ^i)))) := by
    have hω : (ζ^i)^k=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
    obtain ⟨hθ0,hθ1⟩ := branch_root_correction hk hmk c b hc0 hc1 hb0 hb1 _ hω
    rw [←stableBranchValue_correct hm hd t ht η hη _ hθ0 hθ1]
    simp only [aeval_comp,B,h]
  have he := (nonlinearTrace_rep hk hζ a c b h hc0 ha).eval B hnil
  rw [aeval_comp] at he
  unfold stableAveragePatch
  simp only [hpart]
  have hsum : ((k:ℂ)⁻¹) • ∑ i ∈ Finset.range k,aeval B (a.comp (h.comp (jetBranch c b (ζ^i))))=
      aeval B (nonlinearTrace k ζ a c b h) := by
    simp [nonlinearTrace,Algebra.algebraMap_eq_smul_one]
  change aeval B a * _ = _
  rw [hsum,he,map_mul,aeval_X]

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: PowerTowerWindow.lean -/

/-! Real coordinate pairings for the actual late split trees. In contrast
with a generic window hypothesis, the polynomials and operators in this
file are obtained from the constructed matrices; only a quantitative
mass statement about arbitrary input vectors and dual functionals remains.
Uncompiled source. -/
noncomputable section
open MeasureTheory Polynomial Filter Classical
open scoped BigOperators Matrix Topology
namespace PositiveInvariantSubspace.LJW

variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN
local notation "s" => powerNodes N hN

def rawChild (n : ℕ) (b : Bool) (v : RawVec g (n+1)) : RawVec g n :=
  fun i=> v ((g).slots n (.inl (i,b)))

theorem powerDup_mulVec_child (n : ℕ) (A B : RawMatrix g n) (v : RawVec g (n+1))
    (i : Fin ((g).d n)) (b : Bool) :
    (powerDup N hN n A B *ᵥ v) ((g).slots n (.inl (i,b)))=
      ((if b then B else A) *ᵥ rawChild N hN n b v) i := by
  classical
  rw [Matrix.mulVec_apply_eq_sum,←((g).slots n).sum_comp
    (fun j=> powerDup N hN n A B ((g).slots n (.inl (i,b))) j*v j)]
  cases b <;> simp [powerDup_slots,duplicateMatrix,rawChild,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,Matrix.mulVec_apply_eq_sum]

theorem powerDup_mulVec_fresh (n : ℕ) (A B : RawMatrix g n) (v : RawVec g (n+1))
    (i : Fin ((g).extra n)) : (powerDup N hN n A B *ᵥ v) ((g).slots n (.inr i))=0 := by
  classical
  rw [Matrix.mulVec_apply_eq_sum,←((g).slots n).sum_comp
    (fun j=> powerDup N hN n A B ((g).slots n (.inr i)) j*v j)]
  apply Finset.sum_eq_zero
  intro j _
  cases j <;> simp [powerDup_slots,duplicateMatrix]

/-- The two copies contribute precisely half of their raw weighted scores.
Fresh reserve coordinates do not contribute. -/
theorem powerDup_pair (n : ℕ) (A B : RawMatrix g n) (v u : RawVec g (n+1)) :
    rawPair (cellWeight g (n+1)) (powerDup N hN n A B *ᵥ v) u =
      (rawPair (cellWeight g n) (A *ᵥ rawChild N hN n false v) (rawChild N hN n false u)+
       rawPair (cellWeight g n) (B *ᵥ rawChild N hN n true v) (rawChild N hN n true u))/2 := by
  classical
  unfold rawPair
  rw [←((g).slots n).sum_comp (fun i=>(cellWeight g (n+1) i:ℂ)*
    (powerDup N hN n A B *ᵥ v) i*star (u i))]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
    powerDup_mulVec_fresh,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,
    cellWeight_old,powerDup_mulVec_child,Bool.false_eq_true,if_false,if_true]
  rw [←Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  simp only [rawChild]
  ring

/-- Raw dual coefficients of an arbitrary continuous functional on actual Lp.
This definition does not require a Radon--Nikodym representation. -/
def rawDualCoeffs (p : Exponent) (n : ℕ) (φ : L p→L[ℂ]ℂ) : RawVec g n :=
  fun i=> star (φ (rawIndicator p (towerCell g n i)))/(cellWeight g n i:ℂ)

theorem rawDual_pair (p : Exponent) (n : ℕ) (φ : L p→L[ℂ]ℂ) (v : RawVec g n) :
    φ (rawRealize g p n v)=rawPair (cellWeight g n) v (rawDualCoeffs N hN p n φ) := by
  classical
  unfold rawRealize rawPair rawDualCoeffs
  simp only [map_sum,map_smul,smul_eq_mul,Complex.star_def,map_div₀,starRingEnd_self_apply,Complex.conj_ofReal]
  apply Finset.sum_congr rfl
  intro i _
  have hw : (cellWeight g n i:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (cellWeight_pos g n i).ne'
  field_simp [hw]
  <;> ring

/-- Fraction of descendant leaves at which the actual finite Reach test is
satisfied. Leaves include the entire base-stage coordinates; subsequent
fresh coordinates never enter the duplicated block. -/
def reachFraction (k j : ℕ) :
    (h : ℕ) → RawVec g (j+1+h) → RawVec g (j+1+h) → ℝ
  | 0,v,u => if CopyPowerTest (K:=stageK j) N (stepLeft N hN j) (stepRight N hN j)
      (cellWeight g (j+1)) (nodeTestLower j) (nodeTestLower j)
      (nodeTestUpper j) (nodeTestUpper j) k v u then 1 else 0
  | h+1,v,u => (reachFraction k j h (rawChild N hN (j+1+h) false v) (rawChild N hN (j+1+h) false u)+
    reachFraction k j h (rawChild N hN (j+1+h) true v) (rawChild N hN (j+1+h) true u))/2

/-- Choose the actual Reach witness independently at every useful leaf;
choose the actual zero polynomial at bad leaves. Inductively the pairing
of the disjoint sum is bounded below by mu times the exact good fraction. -/
theorem reachTree_exists (k j h : ℕ) (v u : RawVec g (j+1+h)) :
    ∃ T : PowerTree N hN k (j+1) h,
      (s (j+1)).mu*reachFraction N hN k j h v u≤
        (rawPair (cellWeight g (j+1+h)) (patchTarget (powerDup N hN) T *ᵥ v) u).re := by
  classical
  induction h with
  | zero=>
    by_cases ht : CopyPowerTest (K:=stageK j) N (stepLeft N hN j) (stepRight N hN j)
      (cellWeight g (j+1)) (nodeTestLower j) (nodeTestLower j)
      (nodeTestUpper j) (nodeTestUpper j) k v u
    · obtain ⟨A,hA,hpair⟩ := (powerNodes_follows N hN j).reach k v u ht
      exact ⟨.leaf A hA,by simpa [reachFraction,ht,patchTarget] using hpair⟩
    · exact ⟨.leaf 0 (towerPowerBall_zero N hN k (j+1)),by simp [reachFraction,ht,patchTarget,rawPair]⟩
  | succ h ih=>
    obtain ⟨L,hL⟩ := ih (rawChild N hN (j+1+h) false v) (rawChild N hN (j+1+h) false u)
    obtain ⟨R,hR⟩ := ih (rawChild N hN (j+1+h) true v) (rawChild N hN (j+1+h) true u)
    refine ⟨.fork L R,?_⟩
    erw [patchTarget,powerDup_pair]
    have hsum := add_le_add hL hR
    have hdiv := div_le_div_of_nonneg_right hsum (by norm_num : (0:ℝ)≤2)
    simp [reachFraction,Complex.div_re] at ⊢
    linarith only [hdiv]

/-- The averaging projection takes values in its actual finite step space.
Its range is finite dimensional and therefore closed. -/
theorem rawProjection_realized (p : Exponent) (hp : p.val≠⊤) (n : ℕ) (x : L p) :
    ∃ v : RawVec g n,rawProjection g p hp n x=rawRealize g p n v := by
  let V : Submodule ℂ (L p) := LinearMap.range (rawLinear g p n)
  haveI : FiniteDimensional ℂ V := LinearMap.finiteDimensional_range (rawLinear g p n)
  have hclosed : IsClosed {y : L p | rawProjection g p hp n y∈V} :=
    V.closed_of_finiteDimensional.preimage (rawProjection g p hp n).continuous
  have h : rawProjection g p hp n x∈V := by
    apply (rawTail_dense g p hp n).induction (P:=fun y=> rawProjection g p hp n y∈V) _ hclosed
    intro y hy
    obtain ⟨k,v,rfl⟩ := Set.mem_iUnion.mp hy
    rw [(rawProjection_spec g p hp n).1 k v]
    exact ⟨rawDown g n k v,rfl⟩
  obtain ⟨v,hv⟩ := h
  exact ⟨v,hv.symm⟩

/-- A unique raw coordinate vector of each actual projection. -/
def projectionCoords (p : Exponent) (hp : p.val≠⊤) (n : ℕ) (x : L p) : RawVec g n :=
  (rawProjection_realized N hN p hp n x).choose

theorem projectionCoords_spec (p : Exponent) (hp : p.val≠⊤) (n : ℕ) (x : L p) :
    rawProjection g p hp n x=rawRealize g p n (projectionCoords N hN p hp n x) :=
  (rawProjection_realized N hN p hp n x).choose_spec

/-- Gamma tends to zero for the concrete tower, uniformly in all finite p. -/
theorem powerGamma_tendsto : Tendsto (fun n=> nodeGamma N hN (s n)) atTop (𝓝 0) := by
  have hinit : (s 0).mu=1 := (powerNodes_initial N hN).2.2.1
  have hbound (n : ℕ) : nodeGamma N hN (s n)≤ dyadic (n+4) := by
    have hm := powerNodes_margin_le N hN (Nat.zero_le n)
    rw [hinit] at hm
    unfold nodeGamma
    exact mul_le_of_le_one_right (by unfold dyadic; positivity) hm
  have hlim : Tendsto (fun n=> dyadic (n+4)) atTop (𝓝 0) := by
    unfold dyadic
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num)).comp
      (by simpa [Nat.add_comm] using tendsto_add_atTop_nat 4)
  exact squeeze_zero (fun n=>(nodeGamma_pos N hN (s n)).le) hbound hlim

/-- Use only the actual coordinate fraction estimate as input. All the
polynomial/finite-matrix witnesses in the infinite window are constructed
here from the one tower. No assumption of cyclicity or Split at infinitely
many arbitrary levels remains. -/
theorem forwardWindow_of_fraction (p : Exponent) (hp : p.val≠⊤) (k j : ℕ) (hk : 0< k)
    (hkj : k≤ j+1) (x : L p) (φ : L p→L[ℂ]ℂ) (ρ : ℝ) (hρ : 0<ρ)
    (hγ : 2*dyadic (j+1+4)≤ρ/4)
    (hfrac : ∀ h,ρ≤ reachFraction N hN k j h
      (projectionCoords N hN p hp (j+1+h) x) (rawDualCoeffs N hN p (j+1+h) φ)) :
    FixedReachWindow ((powerLimit N hN p hp false)^k) (rawProjection g p hp)
      (fun n=> nodeGamma N hN (s n)) x φ := by
  refine ⟨j+1,(s (j+1)).mu*ρ,mul_pos (s (j+1)).mu_pos hρ,?_⟩
  intro l hl
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le hl
  let v := projectionCoords N hN p hp (j+1+h) x
  let u := rawDualCoeffs N hN p (j+1+h) φ
  obtain ⟨T,hT⟩ := reachTree_exists N hN k j h v u
  obtain ⟨q,B,hB,he,hq⟩ := powerTree_limit_approx N hN p hp hk (by omega : k≤(j+1)+1) T
  let D := rawHat g p hp (j+1+h) (patchTarget (powerDup N hN) T)
  refine ⟨q,B,D,hB,?_,?_,hq⟩
  · rw [projectionCoords_spec N hN p hp (j+1+h) x]
    change (s (j+1)).mu*ρ≤(φ (rawHat g p hp (j+1+h) _ (rawRealize g p (j+1+h) v))).re
    erw [rawHat_spec g p hp (j+1+h) _ 0 v,rawDual_pair N hN p (j+1+h) φ]
    exact (mul_le_mul_of_nonneg_left (hfrac h) (s (j+1)).mu_pos.le).trans hT
  · calc
      ‖D-B‖≤(s (j+1)).mu*(2*dyadic (j+1+4)) := he
      _ ≤ (s (j+1)).mu*(ρ/4) := mul_le_mul_of_nonneg_left hγ (s (j+1)).mu_pos.le
      _ = _ := by ring

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalSeparatorReach.lean -/

/-! Uniform nonlinear Reach on the actual ungraded separator graph.
Q is chosen from the two end masses, then R is chosen independently of
the jet from the prescribed coefficient bound and known dimension.
No additional finite Reach hypothesis is used. Uncompiled source. -/
noncomputable section
open Polynomial
open scoped Matrix BigOperators
namespace PositiveInvariantSubspace.LJW
namespace SeparatorData
variable {d b K : ℕ} (P : SeparatorData d b K)

theorem uniform_jet_physical_reach (N C Lmin : ℕ) (hNone : N=1) (hN : 0< N) (hK : 0< K)
    (hD : d+b≤ K*C) (hlen : P.len=fun i=> gradedLength N K C i.val)
    (hlo : ∀ i : Fin K,Lmin≤ P.len i) (hdL : d≤ Lmin) (hbL : b≤ Lmin)
    (hA : LowerWidth P.A 1) (hB : LowerWidth P.B 1)
    (hsubA : ∀ i j : Fin d,i.val=j.val+1 → P.A i j≠0)
    (hsubB : ∀ i j : Fin b,i.val=j.val+1 → P.B i j≠0)
    (u0 y0 V W U : ℝ) (hu0 : 0< u0) (hy0 : 0< y0) (hV : 0≤ V) (hW : 0≤ W)
    (hU : 1≤ U) :
    ∃ Q : ℝ,1≤ Q ∧ ∃ m : ℝ,0< m ∧
    ∀ R : ℝ,1≤ R →
    4*(P.dimension N:ℝ)*(((P.dimension N:ℝ)*U)^(P.dimension N))*((K:ℝ)+1/2)≤ R →
    ∀ k : ℕ,0< k → k∣K → ∀ u : JetPoly,u.coeff 0=1 →
    (∀ j< P.dimension N,‖u.coeff j‖≤ U) →
    ∀ v y : Fin (P.dimension N)→ℂ,
      let a := fun i=> v (P.layoutEmbedding N hN i)
      let c := fun i=> y (P.layoutEmbedding N hN i)
      u0≤ coeffL1 (fun i : Fin d=> a (P.oldV i)) →
      y0≤ coeffL1 (fun i : Fin b=> c (P.newV i)) →
      (∀ i : Internal P.len,‖a (P.intV i)‖≤ V) →
      (∀ i : Internal P.len,‖c (P.intV i)‖≤ W) →
      ∃ n : Fin (P.dimension N),k∣n.val ∧ Lmin≤ n.val ∧
        m/R^(P.dimension N-1)≤‖∑ i,y i*((aeval (P.physicalMatrixAt N hN Q R) (X^k*u))^(n.val/k) *ᵥ v) i‖ := by
  obtain ⟨cF,hcF,hF⟩ := lastObservation_uniform P.A P.hd hA hsubA
  obtain ⟨cH,hcH,hH⟩ := firstObservation_uniform P.B P.hb hB hsubB
  obtain ⟨c,hc,hconv⟩ := arrayConvolution_uniform_lower d b
  let cf := cF*u0
  let ch := cH*y0
  let Q := reachQ c cf ch (Fintype.card (Internal P.len):ℝ) V W
  have hcf : 0< cf := mul_pos hcF hu0
  have hch : 0< ch := mul_pos hcH hy0
  have hQ : 1≤ Q := reachQ_ge_one c cf ch _ V W
  let D := P.dimension N
  have hDp : 0< D := by dsimp [D,dimension]; have := P.hb; omega
  have hDr : 0<(D:ℝ) := by exact_mod_cast hDp
  have hQp : 0< Q := lt_of_lt_of_le zero_lt_one hQ
  let m := Q^P.H*c*cf*ch/4
  have hm : 0< m := by dsimp [m]; positivity
  refine ⟨Q,hQ,m/(D:ℝ),div_pos hm hDr,?_⟩
  intro R hR hbudget k hk hkK u hu0 hu v y
  dsimp only
  intro hvMass hyMass hvBound hyBound
  let a : P.Vertex→ℂ := fun i=> v (P.layoutEmbedding N hN i)
  let z : P.Vertex→ℂ := fun i=> y (P.layoutEmbedding N hN i)
  let S := P.scaled Q R
  have hfl : cf≤ coeffL1 (S.leftCoeffs a) := by
    calc
      cf≤ cF*coeffL1 (fun i : Fin d=> a (P.oldV i)) := mul_le_mul_of_nonneg_left hvMass hcF.le
      _≤ coeffL1 (fun n : Fin d=>(R:ℂ)^n.val*P.leftCoeffs a n) := hF _ R hR
      _=coeffL1 (S.leftCoeffs a) := by exact congrArg coeffL1 (funext fun i => (P.scaled_leftCoeffs Q R a i).symm)
  have hgl : ch≤ coeffL1 (S.rightCoeffs z) := by
    calc
      ch≤ cH*coeffL1 (fun i : Fin b=> z (P.newV i)) := mul_le_mul_of_nonneg_left hyMass hcH.le
      _≤ coeffL1 (fun n : Fin b=>(R:ℂ)^n.val*P.rightCoeffs z n) := hH _ R hR
      _=coeffL1 (S.rightCoeffs z) := by exact congrArg coeffL1 (funext fun i => (P.scaled_rightCoeffs Q R z i).symm)
  have hgconv := hconv (S.leftCoeffs a) (S.rightCoeffs z)
  have hsect : ∀ i,arrayConvolution (S.leftCoeffs a) (S.rightCoeffs z) i≠0 → Nat.gcd N k∣i.val := by
    intro i hi
    simp [hNone]
  have hwin := S.actual_window_bounds N C k Lmin D hN hK hk hkK hD hlen hlo
    (P.layout_contains_windows N hN hK) hdL hbL c cf ch V W hc hcf hch hV hW
    (by rfl) a z hsect hfl hgl hgconv hvBound hyBound
  have hSA : LowerWidth S.A 1 := by
    intro i j hij
    change ((R:ℂ) • P.A) i j=0
    simp [hA i j hij]
  have hSB : LowerWidth S.B 1 := by
    intro i j hij
    change ((R:ℂ) • P.B) i j=0
    simp [hB i j hij]
  have hGA : GradedWidth S.A N 1 := by
    intro i j hij
    rw [hNone]
    simp [Nat.ModEq,Nat.mod_one]
  have hGB : GradedWidth S.B N 1 := by
    intro i j hij
    rw [hNone]
    simp [Nat.ModEq,Nat.mod_one]
  let A := S.coordinateMatrix N hN
  have hnil : A^D=0 := rawLower_nilpotent A
    (S.coordinate_lower_graded N hN (by simp [hNone]) (by simp [hNone])
      (fun i=> by simp [hNone]) hSA hSB hGA hGB).1
  let Z := fun j : Fin D=> rawPair (fun _=>1) (A^j.val *ᵥ v) (fun i=> star (y i))
  have hZ (j : Fin D) (hj : 0< j.val) : Z j=S.powerCoeffs a z D j := by
    change rawPair (fun _=>1) ((S.coordinateMatrix N hN)^j.val *ᵥ v) (fun i=> star (y i))=_
    rw [rawPair_weightedOutput]
    simp only [weightedOutput,Complex.ofReal_one,one_mul,star_star]
    rw [S.coordinate_observe N hN v y j.val hj]
    have heq : S.layoutEmbedding N hN = P.layoutEmbedding N hN := by
      ext i
      rcases i with i | a | i | i <;> rfl
    rw [heq]
    rfl
  have hsample : sampledCoeff k Lmin Z=sampledCoeff k Lmin (S.powerCoeffs a z D) := by
    funext j
    by_cases hj : k∣j.val ∧ Lmin≤ j.val
    · simp only [sampledCoeff,if_pos hj]
      exact hZ j (by have := P.hd; omega)
    · simp [sampledCoeff,hj]
  have hhigh : highCoeff Lmin Z=highCoeff Lmin (S.powerCoeffs a z D) := by
    funext j
    by_cases hj : Lmin≤ j.val
    · simp only [highCoeff,if_pos hj]
      exact hZ j (by have := P.hd; omega)
    · simp [highCoeff,hj]
  let M := coeffL1 (arrayConvolution (S.leftCoeffs a) (S.rightCoeffs z))
  have hM : c*cf*ch≤ M := (mul_le_mul (mul_le_mul_of_nonneg_left hfl hc.le) hgl hch.le (mul_nonneg hc.le (hcf.le.trans hfl))).trans hgconv
  have hMp : 0< M := (by positivity : 0< c*cf*ch).trans_le hM
  obtain ⟨j,hjk,hjL,hj⟩ := actual_jet_reach_from_window (K:=K) hDp A hnil
    (fun _=>1) v (fun i=> star (y i)) k Lmin hk R U M (Q^P.H) hR hU hMp
    (by positivity) u hu0 hu (by erw [hsample]; exact hwin.1)
    (by erw [hhigh]; exact hwin.2) hbudget
  refine ⟨j,hjk,hjL,?_⟩
  have hden : 0<4*(D:ℝ)*R^(D-1) := by positivity
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM (pow_nonneg hQp.le P.H)) hden.le
  have he : (m/(D:ℝ))/R^(D-1)=Q^P.H*(c*cf*ch)/(4*(D:ℝ)*R^(D-1)) := by dsimp [m]; ring
  rw [he]
  refine hh.trans ?_
  change Q^P.H*M/(4*(D:ℝ)*R^(D-1))≤_
  rw [rawPair_weightedOutput] at hj
  simpa only [A,physicalMatrixAt,S,weightedOutput,Complex.ofReal_one,one_mul,star_star] using! hj

end SeparatorData
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalJetContinuity.lean -/

/-! Continuity of the finite jet constructions, coefficient by coefficient.
No topology on divergent power series is used. The stable selector contains
no inverse of eta. These are uncompiled proof scripts. -/
noncomputable section
open Polynomial
open scoped Matrix BigOperators
namespace PositiveInvariantSubspace.LJW

section PolynomialContinuity
variable {Z : Type*} [TopologicalSpace Z]

def JetCoeffContinuous (p : Z→JetPoly) : Prop :=
  ∀ j : ℕ, Continuous (fun x=> (p x).coeff j)

theorem jetContinuous_const (p : JetPoly) : JetCoeffContinuous (fun _ : Z=> p) :=
  fun _=> continuous_const

theorem JetCoeffContinuous.C {z : Z→ℂ} (hz : Continuous z) :
    JetCoeffContinuous (fun x=> Polynomial.C (z x)) := by
  intro j
  by_cases hj : j=0
  · subst j; simpa using hz
  · simpa [coeff_C,hj] using (continuous_const : Continuous (fun _ : Z=>(0:ℂ)))

theorem JetCoeffContinuous.add {p q : Z→JetPoly} (hp : JetCoeffContinuous p)
    (hq : JetCoeffContinuous q) : JetCoeffContinuous (fun x=> p x+q x) := by
  intro j
  simpa only [coeff_add] using! (hp j).add (hq j)

theorem JetCoeffContinuous.sub {p q : Z→JetPoly} (hp : JetCoeffContinuous p)
    (hq : JetCoeffContinuous q) : JetCoeffContinuous (fun x=> p x-q x) := by
  intro j
  simpa only [coeff_sub] using! (hp j).sub (hq j)

theorem JetCoeffContinuous.mul {p q : Z→JetPoly} (hp : JetCoeffContinuous p)
    (hq : JetCoeffContinuous q) : JetCoeffContinuous (fun x=> p x*q x) := by
  intro j
  simp only [coeff_mul]
  exact continuous_finset_sum _ (fun i _=>(hp i.1).mul (hq i.2))

theorem JetCoeffContinuous.pow {p : Z→JetPoly} (hp : JetCoeffContinuous p) (n : ℕ) :
    JetCoeffContinuous (fun x=>(p x)^n) := by
  induction n with
  | zero=> simpa using (jetContinuous_const (Z:=Z) (1:JetPoly))
  | succ n ih=> simpa only [pow_succ] using ih.mul hp

theorem JetCoeffContinuous.sum {α : Type*} (s : Finset α) (p : α→Z→JetPoly)
    (hp : ∀ i∈s,JetCoeffContinuous (p i)) : JetCoeffContinuous (fun x=>∑ i ∈ s,p i x) := by
  intro j
  simp only [finsetSum_coeff]
  exact continuous_finset_sum _ (fun i hi=> hp i hi j)

theorem JetCoeffContinuous.divX {p : Z→JetPoly} (hp : JetCoeffContinuous p) :
    JetCoeffContinuous (fun x=>(p x).divX) := by
  intro j
  simpa only [coeff_divX] using hp (j+1)

/-- Composition is coefficientwise continuous when the inner constant is
zero, because only the first n+1 outer coefficients can affect degree n. -/
theorem JetCoeffContinuous.comp {p q : Z→JetPoly} (hp : JetCoeffContinuous p)
    (hq : JetCoeffContinuous q) (hq0 : ∀ x,(q x).coeff 0=0) :
    JetCoeffContinuous (fun x=>(p x).comp (q x)) := by
  intro n
  have he (x : Z) : ((p x).comp (q x)).coeff n=
      ∑ j : Fin (n+1),(p x).coeff j.val*((q x)^j.val).coeff n := by
    have h := ((jetEq_truncate (n+1) (p x)).comp_outer (hq0 x))
    rw [←(jetEq_iff _ _ _).mp h n (by omega)]
    simp [rawPowerRep,sum_comp,mul_comp,pow_comp,C_comp,X_comp,finsetSum_coeff,coeff_C_mul]
  simp_rw [he]
  exact continuous_finset_sum _ (fun j _=>(hp j.val).mul ((hq.pow j.val) n))

theorem jetUnitRoot_continuous (k : ℕ) {u : Z→JetPoly} (hu : JetCoeffContinuous u) (n : ℕ) :
    JetCoeffContinuous (fun x=> jetUnitRoot k (u x) n) := by
  induction n with
  | zero=> exact jetContinuous_const 1
  | succ n ih=>
    have hz := ((hu (n+1)).sub ((ih.pow k) (n+1))).div_const (k:ℂ)
    exact ih.add ((JetCoeffContinuous.C hz).mul (jetContinuous_const (X^(n+1))))

theorem jetCoordinate_continuous (k D : ℕ) {u : Z→JetPoly} (hu : JetCoeffContinuous u) :
    JetCoeffContinuous (fun x=> jetCoordinate k D (u x)) :=
  (jetContinuous_const X).mul (jetUnitRoot_continuous k hu D)

theorem jetLeftInverse_continuous {c : Z→JetPoly} (hc : JetCoeffContinuous c)
    (hc0 : ∀ x,(c x).coeff 0=0) (n : ℕ) :
    JetCoeffContinuous (fun x=> jetLeftInverse (c x) n) := by
  induction n with
  | zero=> exact jetContinuous_const X
  | succ n ih=>
    exact ih.sub ((JetCoeffContinuous.C ((ih.comp hc hc0) (n+2))).mul (jetContinuous_const (X^(n+2))))

theorem jetBranch_continuous {c b : Z→JetPoly} (hc : JetCoeffContinuous c)
    (hb : JetCoeffContinuous b) (hc0 : ∀ x,(c x).coeff 0=0) (ω : ℂ) :
    JetCoeffContinuous (fun x=> jetBranch (c x) (b x) ω) :=
  hb.comp ((jetContinuous_const (Polynomial.C ω)).mul hc) (by intro x; simp [hc0 x])

end PolynomialContinuity

section MatrixContinuity
variable {Z ι : Type*} [TopologicalSpace Z] [Fintype ι] [DecidableEq ι]

def JetMatrixContinuous (A : Z→Matrix ι ι ℂ) : Prop :=
  ∀ i j,Continuous (fun x=> A x i j)

theorem jetMatrix_const (A : Matrix ι ι ℂ) : JetMatrixContinuous (fun _ : Z=> A) :=
  fun _ _=> continuous_const

theorem JetMatrixContinuous.add {A B : Z→Matrix ι ι ℂ} (hA : JetMatrixContinuous A)
    (hB : JetMatrixContinuous B) : JetMatrixContinuous (fun x=> A x+B x) := by
  intro i j
  exact (hA i j).add (hB i j)

theorem JetMatrixContinuous.neg {A : Z→Matrix ι ι ℂ} (hA : JetMatrixContinuous A) :
    JetMatrixContinuous (fun x=>-A x) := by
  intro i j
  exact (hA i j).neg

theorem JetMatrixContinuous.mul {A B : Z→Matrix ι ι ℂ} (hA : JetMatrixContinuous A)
    (hB : JetMatrixContinuous B) : JetMatrixContinuous (fun x=> A x*B x) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact continuous_finset_sum _ (fun k _=>(hA i k).mul (hB k j))

theorem JetMatrixContinuous.pow {A : Z→Matrix ι ι ℂ} (hA : JetMatrixContinuous A) (n : ℕ) :
    JetMatrixContinuous (fun x=>(A x)^n) := by
  induction n with
  | zero=> simpa using (jetMatrix_const (Z:=Z) (1:Matrix ι ι ℂ))
  | succ n ih=> simpa only [pow_succ] using ih.mul hA

theorem JetMatrixContinuous.smul {A : Z→Matrix ι ι ℂ} (hA : JetMatrixContinuous A)
    {c : Z→ℂ} (hc : Continuous c) : JetMatrixContinuous (fun x=> c x • A x) := by
  intro i j
  exact hc.mul (hA i j)

theorem JetMatrixContinuous.sum {α : Type*} (s : Finset α) (A : α→Z→Matrix ι ι ℂ)
    (hA : ∀ k∈s,JetMatrixContinuous (A k)) : JetMatrixContinuous (fun x=>∑ k ∈ s,A k x) := by
  intro i j
  simp only [Matrix.sum_apply]
  exact continuous_finset_sum _ (fun k hk=> hA k hk i j)

/-- Varying polynomial evaluation is a finite sum when the argument is
nilpotent with a fixed cutoff. This also handles varying-degree inputs. -/
theorem JetMatrixContinuous.aeval {A : Z→Matrix ι ι ℂ} (hA : JetMatrixContinuous A)
    (D : ℕ) (hn : ∀ x,(A x)^D=0) {p : Z→JetPoly} (hp : JetCoeffContinuous p) :
    JetMatrixContinuous (fun x=> aeval (A x) (p x)) := by
  have he (x : Z) : Polynomial.aeval (A x) (p x)=∑ j : Fin D,(p x).coeff j.val • (A x)^j.val := by
    rw [←(jetEq_truncate D (p x)).eval (A x) (hn x)]
    simp [rawPowerRep,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul]
  intro i j
  simp_rw [he]
  exact JetMatrixContinuous.sum (Finset.univ : Finset (Fin D)) (fun k x => (p x).coeff k.val • (A x)^k.val)
    (fun k _=>(hA.pow k.val).smul (hp k.val)) i j

/-- A commuting element commutes with polynomial evaluation. -/
theorem commute_matrix_aeval (D B : Matrix ι ι ℂ) (h : Commute D B) (p : JetPoly) :
    Commute D (aeval B p) := by
  rw [matrix_aeval_support]
  change D*(∑ i ∈ p.support,p.coeff i • B^i)=(∑ i ∈ p.support,p.coeff i • B^i)*D
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _=>((h.pow_right i).smul_right (p.coeff i)).eq)

end MatrixContinuity

/-- The stable branch has a d-th power equal to zero even at eta=0. -/
theorem stableBranchValue_nilpotent {m d : ℕ} (hm : 2≤ m) (t : SquareMatrix d) (ht : t^d=0)
    (η : ℝ) (θ : JetPoly) : (stableBranchValue (m:=m) t η θ)^d=0 := by
  let B := rawCompanion m t η
  let D := rawDiagonal m t
  let v := aeval B (branchUnit θ)
  let L := aeval B (branchCorrection m θ)
  have hDB : Commute D B := (rawCompanion_identity hm t η).1
  have hv : Commute D v := commute_matrix_aeval D B hDB _
  have hL : Commute D L := commute_matrix_aeval D B hDB _
  have hDL : Commute D (-D*L) := (Commute.refl D).neg_right.mul_right hL
  let G := ∑ i ∈ Finset.range d,(-D*L)^i
  have hG : Commute D G := by
    change D*G=G*D
    dsimp [G]
    rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _=>(hDL.pow_right i).eq)
  change (D*v^m*G)^d=0
  rw [mul_assoc,((hv.pow_right m).mul_right hG).mul_pow,rawDiagonal_nilpotent t ht,zero_mul]

theorem rawCompanion_continuous {Z : Type*} [TopologicalSpace Z] {m d : ℕ}
    (t : SquareMatrix d) {η : Z→ℝ} (hη : Continuous η) :
    JetMatrixContinuous (fun x=> rawCompanion m t (η x)) := by
  intro i j
  dsimp only [rawCompanion]
  split_ifs <;> fun_prop

theorem stableBranchValue_continuous {Z : Type*} [TopologicalSpace Z] {m d : ℕ}
    (hm : 2≤ m) (t : SquareMatrix d) (ht : t^d=0) {η : Z→ℝ} (hη : Continuous η)
    {θ : Z→JetPoly} (hθ : JetCoeffContinuous θ) :
    JetMatrixContinuous (fun x=> stableBranchValue (m:=m) t (η x) (θ x)) := by
  have hB := rawCompanion_continuous (m:=m) t hη
  have hD := jetMatrix_const (Z:=Z) (rawDiagonal m t)
  have hnil := fun x : Z=> rawCompanion_nilpotent hm t ht (η x)
  have hv := hB.aeval (m*d) hnil hθ.divX
  have hL := hB.aeval (m*d) hnil ((hθ.divX.pow (m-1)).sub (jetContinuous_const 1)).divX
  exact (hD.mul (hv.pow m)).mul (JetMatrixContinuous.sum (Finset.range d) _
    (fun i _=>(hD.neg.mul hL).pow i))

theorem stableAveragePatch_continuous {Z : Type*} [TopologicalSpace Z] {m d : ℕ}
    (hm : 2≤ m) (k : ℕ) (ζ : ℂ) (t : SquareMatrix d) (ht : t^d=0)
    {η : Z→ℝ} (hη : Continuous η) {a c b : Z→JetPoly}
    (ha : JetCoeffContinuous a) (hc : JetCoeffContinuous c) (hb : JetCoeffContinuous b)
    (hc0 : ∀ x,(c x).coeff 0=0) :
    JetMatrixContinuous (fun x=> stableAveragePatch (m:=m) k ζ t (η x) (a x) (c x) (b x)) := by
  have hA := (rawCompanion_continuous (m:=m) t hη).aeval (m*d)
    (fun x=> rawCompanion_nilpotent hm t ht (η x)) ha
  have hpart (i : ℕ) := (stableBranchValue_continuous hm t ht hη
    (jetBranch_continuous hc hb hc0 (ζ^i))).aeval d
    (fun x=> stableBranchValue_nilpotent hm t ht (η x) (jetBranch (c x) (b x) (ζ^i))) ha
  exact hA.mul ((JetMatrixContinuous.sum (Finset.range k) _ (fun i _=> hpart i)).smul continuous_const)

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: DescendantMass.lean -/

/-! Actual descendant cells in the prescribed Lebesgue tower. All identities
use the actual slot embeddings and weights. No probability distribution on
an assumed set of copies is supplied as a hypothesis. Uncompiled source. -/
noncomputable section
open MeasureTheory Classical
open scoped BigOperators
namespace PositiveInvariantSubspace.LJW

/-- A word of copy choices, with the last split outermost. -/
def CopyWord : ℕ → Type
  | 0 => Unit
  | h+1 => CopyWord h × Bool

instance copyWordFintype (h : ℕ) : Fintype (CopyWord h) := by
  induction h with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ h ih =>
    letI := ih
    exact inferInstanceAs (Fintype (CopyWord h × Bool))

instance copyWordDecidableEq (h : ℕ) : DecidableEq (CopyWord h) := Classical.decEq _

theorem copyWord_card (h : ℕ) : Fintype.card (CopyWord h) = 2^h := by
  induction h with
  | zero => change Fintype.card Unit = 2^0; simp
  | succ h ih =>
    change Fintype.card (CopyWord h × Bool) = _
    rw [Fintype.card_prod, Fintype.card_bool, ih, pow_succ]

def copyWeight (h : ℕ) : ℝ := (2:ℝ)⁻¹ ^ h

theorem copyWeight_pos (h : ℕ) : 0 < copyWeight h := by unfold copyWeight; positivity

theorem copyWeight_succ (h : ℕ) : copyWeight (h+1)=copyWeight h/2 := by
  unfold copyWeight
  rw [pow_succ]
  ring

theorem copyWeight_sum (h : ℕ) : ∑ _ : CopyWord h, copyWeight h = 1 := by
  rw [Finset.sum_const, Finset.card_univ, copyWord_card, nsmul_eq_mul]
  push_cast
  unfold copyWeight
  rw [inv_pow, mul_inv_cancel₀ (by positivity : (2:ℝ)^h ≠ 0)]

/-- Actual position of an old cell in a late descendant copy. -/
def descendant (g : CellLayout) (n : ℕ) : (h : ℕ) → CopyWord h → Fin (g.d n) → Fin (g.d (n+h))
  | 0, _, i => i
  | h+1, s, i => g.slots (n+h) (.inl (descendant g n h s.1 i,s.2))

theorem descendant_joint_injective (g : CellLayout) (n h : ℕ) :
    Function.Injective (fun a : CopyWord h × Fin (g.d n) => descendant g n h a.1 a.2) := by
  induction h with
  | zero =>
    rintro ⟨a,i⟩ ⟨b,j⟩ hij
    exact Prod.ext (show a = b by rfl) hij
  | succ h ih =>
    rintro ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩ he
    change g.slots (n+h) (.inl (descendant g n h a i,b)) =
      g.slots (n+h) (.inl (descendant g n h c j,d)) at he
    have hab := Sum.inl.inj ((g.slots (n+h)).injective he)
    have hpair : (a,i) = (c,j) := @ih (a,i) (c,j) (congrArg Prod.fst hab)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
    have hbd : b = d := (Prod.mk.inj hab).2
    subst d
    rfl

def descendantEmbedding (g : CellLayout) (n h : ℕ) :
    (CopyWord h × Fin (g.d n)) ↪ Fin (g.d (n+h)) :=
  ⟨fun a => descendant g n h a.1 a.2,descendant_joint_injective g n h⟩

theorem descendant_weight (g : CellLayout) (n h : ℕ) (s : CopyWord h) (i : Fin (g.d n)) :
    cellWeight g (n+h) (descendant g n h s i) = copyWeight h * cellWeight g n i := by
  induction h with
  | zero => simp [descendant,copyWeight]
  | succ h ih =>
    rcases s with ⟨s,b⟩
    change cellWeight g (n+h+1) (g.slots (n+h) (.inl (descendant g n h s i,b))) = _
    rw [cellWeight_old,ih s,copyWeight_succ]
    ring

/-- Active cells have total weight strictly below one, including all fresh
cells introduced at each step. -/
theorem cellWeight_sum (g : CellLayout) (n : ℕ) :
    ∑ i, cellWeight g n i = towerCut n := by
  induction n with
  | zero => norm_num [cellWeight,towerCell,Cell.length,towerCut,g.d_zero]
  | succ n ih =>
    rw [←(g.slots n).sum_comp (cellWeight g (n+1))]
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,cellWeight_slots,duplicateWeight]
    calc
      _ = (∑ i, cellWeight g n i) + (g.extra n:ℝ)*towerWidth g n := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = towerCut (n+1) := by rw [ih,towerWidth_mul]; ring

/-- Restrict a late vector to one complete descendant copy of the base stage. -/
def descendantVec (g : CellLayout) (n h : ℕ) (s : CopyWord h) (v : RawVec g (n+h)) : RawVec g n :=
  fun i => v (descendant g n h s i)

def selectedDescendants (g : CellLayout) (n h : ℕ) (J : Finset (CopyWord h)) : Finset (Fin (g.d (n+h))) :=
  (J.product (Finset.univ : Finset (Fin (g.d n)))).map (descendantEmbedding g n h)

theorem selectedDescendants_sum (g : CellLayout) (n h : ℕ) (J : Finset (CopyWord h))
    {E : Type*} [AddCommMonoid E] (a : Fin (g.d (n+h)) → E) :
    (∑ j ∈ selectedDescendants g n h J, a j) = ∑ s ∈ J, ∑ i, a (descendant g n h s i) := by
  classical
  erw [selectedDescendants, Finset.sum_map, Finset.sum_product]
  rfl

theorem selectedDescendants_weight (g : CellLayout) (n h : ℕ) (J : Finset (CopyWord h)) :
    ∑ j ∈ selectedDescendants g n h J, cellWeight g (n+h) j ≤ ∑ s ∈ J, copyWeight h := by
  rw [selectedDescendants_sum]
  simp_rw [descendant_weight, ←Finset.mul_sum, cellWeight_sum]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun s _ => mul_le_of_le_one_right (copyWeight_pos h).le (towerCut_bounds n).2.le)

/-- Exact descendant L1 norm sum for any late vector, restricted to selected
copies. Fresh coordinates outside the copies are not counted. -/
theorem selectedDescendants_l1 (g : CellLayout) (n h : ℕ) (J : Finset (CopyWord h))
    (v : RawVec g (n+h)) :
    ∑ j ∈ selectedDescendants g n h J, cellWeight g (n+h) j * ‖v j‖ =
      ∑ s ∈ J, copyWeight h * rawL1 (cellWeight g n) (descendantVec g n h s v) := by
  rw [selectedDescendants_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [descendant_weight,rawL1,descendantVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Descendant moment bound at every finite p. The missing fresh coordinates
can only add nonnegative terms. -/
theorem descendant_moment_le (g : CellLayout) (n h : ℕ) (v : RawVec g (n+h)) (r : ℝ) :
    (∑ s : CopyWord h, copyWeight h * ∑ i, cellWeight g n i * ‖descendantVec g n h s v i‖ ^ r) ≤
      ∑ j, cellWeight g (n+h) j * ‖v j‖ ^ r := by
  classical
  calc
    _ = ∑ j ∈ selectedDescendants g n h Finset.univ, cellWeight g (n+h) j * ‖v j‖ ^ r := by
      rw [selectedDescendants_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [descendant_weight]
      unfold descendantVec
      ring
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun j _ _ => mul_nonneg (cellWeight_pos g _ j).le (Real.rpow_nonneg (norm_nonneg _) _))

/-- Replicate a base vector through every descendant, zero elsewhere. -/
def rawAscend (g : CellLayout) (n : ℕ) : (h : ℕ) → RawVec g n → RawVec g (n+h)
  | 0, v => v
  | h+1, v => rawInclusion g (n+h) (rawAscend g n h v)

theorem rawAscend_realize (g : CellLayout) (p : Exponent) (n h : ℕ) (v : RawVec g n) :
    rawRealize g p (n+h) (rawAscend g n h v) = rawRealize g p n v := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change rawRealize g p (n+h+1) (rawInclusion g (n+h) (rawAscend g n h v)) = _
    rw [rawRealize_inclusion,ih]

theorem rawAscend_descendant (g : CellLayout) (n h : ℕ) (v : RawVec g n) (s : CopyWord h) (i : Fin (g.d n)) :
    rawAscend g n h v (descendant g n h s i) = v i := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rcases s with ⟨s,b⟩
    change rawInclusion g (n+h) (rawAscend g n h v)
      (g.slots (n+h) (.inl (descendant g n h s i,b))) = _
    simpa [rawInclusion,duplicateVector] using ih s

theorem rawAscend_outside (g : CellLayout) (n h : ℕ) (v : RawVec g n) (j : Fin (g.d (n+h)))
    (hj : j ∉ selectedDescendants g n h Finset.univ) : rawAscend g n h v j = 0 := by
  classical
  induction h with
  | zero =>
    exfalso
    apply hj
    exact Finset.mem_map.mpr ⟨((),j),by simp, rfl⟩
  | succ h ih =>
    obtain ⟨a,rfl⟩ := (g.slots (n+h)).surjective j
    rcases a with ⟨i,b⟩ | t
    · have hi : i ∉ selectedDescendants g n h Finset.univ := by
        intro hm
        obtain ⟨⟨s,j⟩,_,he⟩ := Finset.mem_map.mp hm
        apply hj
        exact Finset.mem_map.mpr ⟨((s,b),j),by simp,by change g.slots (n+h) (.inl (descendant g n h s j,b)) = _; rw [show descendant g n h s j = i from he]⟩
      change rawInclusion g (n+h) (rawAscend g n h v) (g.slots (n+h) (.inl (i,b))) = _
      simpa [rawInclusion,duplicateVector] using ih i hi
    · simp [rawAscend,rawInclusion,duplicateVector]

/-- An exact expression for a finite stage's projection of an arbitrary
input relative to an embedded earlier step vector. -/
theorem projection_descendant_error (N : ℕ) (hN : 0< N) (p : Exponent) (hp : p.val≠⊤)
    (n h : ℕ) (x : L p) (v : RawVec (powerCellLayout N hN) n) :
    let g := powerCellLayout N hN
    let y := projectionCoords N hN p hp (n+h) x
    (∑ s : CopyWord h, copyWeight h *
      (‖rawRealize g p n (descendantVec g n h s y - v)‖ ^ p.val.toReal)) ≤
      ‖x-rawRealize g p n v‖ ^ p.val.toReal := by
  classical
  dsimp only
  let g := powerCellLayout N hN
  let y := projectionCoords N hN p hp (n+h) x
  let z := y-rawAscend g n h v
  have hr : 0< p.val.toReal := lt_of_lt_of_le zero_lt_one (finiteExponent_ge_one p hp)
  have moment (m : ℕ) (u : RawVec g m) :
      ‖rawRealize g p m u‖ ^ p.val.toReal = ∑ i, cellWeight g m i * ‖u i‖ ^ p.val.toReal := by
    rw [rawRealize_norm g p hp,←Real.rpow_mul
      (Finset.sum_nonneg (fun i _=> mul_nonneg (cellWeight_pos g m i).le (Real.rpow_nonneg (norm_nonneg _) _))),inv_mul_cancel₀ hr.ne',Real.rpow_one]
  have hdesc (s : CopyWord h) : descendantVec g n h s z = descendantVec g n h s y-v := by
    funext i
    simp [z,descendantVec,rawAscend_descendant]
  have hz : rawRealize g p (n+h) z = rawProjection g p hp (n+h) (x-rawRealize g p n v) := by
    change rawLinear g p (n+h) (y-rawAscend g n h v) = _
    rw [map_sub, map_sub]
    change rawRealize g p (n+h) y - rawRealize g p (n+h) (rawAscend g n h v) = _
    have ha : rawProjection g p hp (n+h) (rawRealize g p n v) =
        rawRealize g p (n+h) (rawAscend g n h v) := by
      rw [←rawAscend_realize g p n h v,rawProjection_fixed]
    rw [←projectionCoords_spec N hN p hp (n+h) x,ha]
  calc
    _ = ∑ s : CopyWord h, copyWeight h * ∑ i, cellWeight g n i * ‖descendantVec g n h s z i‖ ^ p.val.toReal := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hdesc,moment]
    _ ≤ ∑ i, cellWeight g (n+h) i * ‖z i‖ ^ p.val.toReal := descendant_moment_le g n h z _
    _ = ‖rawRealize g p (n+h) z‖ ^ p.val.toReal := (moment _ _).symm
    _ ≤ _ := by
      rw [hz]
      apply Real.rpow_le_rpow (norm_nonneg _) _ hr.le
      calc
        _ ≤ ‖rawProjection g p hp (n+h)‖ * ‖x-rawRealize g p n v‖ := (rawProjection g p hp (n+h)).le_opNorm _
        _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (rawProjection_spec g p hp (n+h)).2

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: PowerTowerAdjoint.lean -/

/-! Conjugate the actual forward polynomial and reverse the finite pairing.
The Split tree itself is unchanged. This gives a true adjoint window, rather
than a statement about the commutant or the adjoint of an assumed cyclic
operator. -/
noncomputable section
open MeasureTheory Polynomial Filter Classical
open scoped BigOperators Matrix Topology
namespace PositiveInvariantSubspace.LJW

section Algebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rawAdjoint_add' (w : ι→ℝ) (A B : Matrix ι ι ℂ) :
    rawAdjoint w (A+B)=rawAdjoint w A+rawAdjoint w B := by
  ext i j
  simp [rawAdjoint,mul_add]

theorem rawAdjoint_smul' (w : ι→ℝ) (z : ℂ) (A : Matrix ι ι ℂ) :
    rawAdjoint w (z • A)=star z • rawAdjoint w A := by
  ext i j
  simp only [rawAdjoint,Matrix.smul_apply,smul_eq_mul,star_mul]
  ring

theorem rawAdjoint_sum' {α : Type*} (w : ι→ℝ) (J : Finset α) (A : α→Matrix ι ι ℂ) :
    rawAdjoint w (∑ j ∈ J,A j)=∑ j ∈ J,rawAdjoint w (A j) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [rawAdjoint_zero']
  | @insert a J ha ih => rw [Finset.sum_insert ha,rawAdjoint_add',ih,Finset.sum_insert ha]

/-- Conjugate each scalar coefficient, without changing any degree. -/
def conjugatePoly (q : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ q.support,C (star (q.coeff j))*X^j

theorem conjugatePoly_coeff (q : ℂ[X]) (j : ℕ) :
    (conjugatePoly q).coeff j=star (q.coeff j) := by
  classical
  rw [conjugatePoly,finsetSum_coeff]
  by_cases h : j∈q.support
  · rw [Finset.sum_eq_single j]
    · simp [coeff_C_mul_X_pow]
    · intro b _ hb
      simp [coeff_C_mul_X_pow,hb,hb.symm]
    · exact fun hn => False.elim (hn h)
  · have hz : q.coeff j=0 := by
      by_contra hn
      exact h (mem_support_iff.mpr hn)
    rw [hz,star_zero]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : b≠j := fun e=> h (e ▸ hb)
    simp [coeff_C_mul_X_pow,hne,hne.symm]

theorem conjugatePoly_support (q : ℂ[X]) : (conjugatePoly q).support=q.support := by
  ext j
  rw [mem_support_iff,mem_support_iff,conjugatePoly_coeff]
  constructor
  · intro h hz
    exact h (by simp [hz])
  · intro h hz
    exact h (by simpa using congrArg star hz)

theorem conjugatePoly_cost (q : ℂ[X]) : rawPolyCost (conjugatePoly q)=rawPolyCost q := by
  unfold rawPolyCost
  rw [conjugatePoly_support]
  simp only [conjugatePoly_coeff,norm_star]

theorem conjugatePoly_powerSupported (k : ℕ) (q : ℂ[X]) (hq : PowerSupported k q) :
    PowerSupported k (conjugatePoly q) := by
  intro j h
  apply hq j
  intro hz
  exact h (by rw [conjugatePoly_coeff,hz,star_zero])

theorem rawAdjoint_aeval (w : ι→ℝ) (hw : ∀ i,0< w i) (A : Matrix ι ι ℂ) (q : ℂ[X]) :
    rawAdjoint w (aeval A q)=aeval (rawAdjoint w A) (conjugatePoly q) := by
  classical
  rw [matrix_aeval_support,rawAdjoint_sum']
  unfold conjugatePoly
  simp only [map_sum,map_mul,map_pow,aeval_C,aeval_X,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [rawAdjoint_smul',rawAdjoint_pow' w hw]

theorem rawPair_conj_swap (w : ι→ℝ) (u v : ι→ℂ) :
    rawPair w u v=star (rawPair w v u) := by
  classical
  unfold rawPair
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [star_mul,star_star,Complex.star_def,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

theorem rawAdjoint_reverse_re (w : ι→ℝ) (hw : ∀ i,0< w i) (A : Matrix ι ι ℂ) (v u : ι→ℂ) :
    (rawPair w (rawAdjoint w A *ᵥ v) u).re=(rawPair w (A *ᵥ u) v).re := by
  rw [rawPair_conj_swap w (rawAdjoint w A *ᵥ v) u,←rawAdjoint_pair w hw A u v]
  simp
end Algebra

variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN
local notation "s" => powerNodes N hN

/-- The old uniform representative cost works for the adjoint as well. -/
theorem powerLimit_adjoint_polynomial (p : Exponent) (hp : p.val≠⊤) (n k : ℕ)
    (hk : 0< k) (A : RawMatrix g n) (hA : RawPowerBall (cellWeight g n) (s n).t k A) :
    ∃ q : ℂ[X], ‖rawHat g p hp n (rawAdjoint (cellWeight g n) A)-
      aeval ((powerLimit N hN p hp true)^k) q‖≤ nodeGamma N hN (s n) := by
  obtain ⟨u,hus,hue,huc⟩ := (s n).rep k A hA
  let v := conjugatePoly u
  have hvs : PowerSupported k v := conjugatePoly_powerSupported k u hus
  obtain ⟨q,_,hq⟩ := powerSupported_eval (powerLimit N hN p hp true) k hk v hvs
  have hz : v.coeff 0=0 := by by_contra h; have hh := (hvs 0 h).1; omega
  have hhat : aeval (powerStageOp N hN p hp true n) v=
      rawHat g p hp n (rawAdjoint (cellWeight g n) A) := by
    rw [powerStageOp,show powerStageMatrix N hN true n=rawAdjoint (cellWeight g n) (s n).t from rfl,
      rawHat_polynomial g p hp n _ _ hz,←rawAdjoint_aeval _ (cellWeight_pos g n),hue]
  refine ⟨q,?_⟩
  rw [hq,←hhat,norm_sub_rev]
  have hv : rawPolyCost v≤(s n).cost := by simpa only [v,conjugatePoly_cost] using huc
  calc
    _ ≤ rawPolyCost v*‖powerLimit N hN p hp true-powerStageOp N hN p hp true n‖ :=
      norm_aeval_difference _ _ (powerLimit_contract N hN p hp true) (powerStageOp_contract N hN p hp true n) v
    _ ≤ (s n).cost*(2*(s (n+1)).delta) := mul_le_mul hv (powerLimit_tail N hN p hp true n)
      (norm_nonneg _) (s n).cost_pos.le
    _ = 2*(s n).cost*(s (n+1)).delta := by ring
    _ ≤ _ := (powerNodes_budget N hN n).2.1

/-- Adjoint the *whole* approximating finite matrix after patching the tree.
No additional error is accumulated with the number of leaves. -/
theorem powerTree_adjoint_limit_approx (p : Exponent) (hp : p.val≠⊤) {k base depth : ℕ}
    (hk : 0< k) (hkb : k≤ base+1) (T : PowerTree N hN k base depth) :
    ∃ (q : ℂ[X]) (B : Op ℂ (L p)), ‖B‖≤1 ∧
      ‖rawHat g p hp (base+depth) (rawAdjoint (cellWeight g (base+depth))
        (patchTarget (powerDup N hN) T))-B‖≤(s base).mu*(2*dyadic (base+4)) ∧
      ‖B-aeval ((powerLimit N hN p hp true)^k) q‖≤ nodeGamma N hN (s (base+depth)) := by
  obtain ⟨A,hA,herr⟩ := powerTree_exists N hN hk hkb T
  let w := cellWeight g (base+depth)
  obtain ⟨q,hq⟩ := powerLimit_adjoint_polynomial N hN p hp (base+depth) k hk A hA
  have hnorm := rawAdjoint_bound w (cellWeight_pos g (base+depth)) A 1 hA.1
  refine ⟨q,rawHat g p hp (base+depth) (rawAdjoint w A),rawHat_bound g p hp _ _ _ hnorm,?_,hq⟩
  rw [norm_sub_rev,←rawHat_sub,←rawAdjoint_sub']
  exact rawHat_bound g p hp _ _ _ (rawAdjoint_bound w (cellWeight_pos g (base+depth)) _ _ herr)

/-- Exchange the input and output finite coordinate vectors before choosing
the original forward patch, then take its weighted adjoint. -/
theorem backwardWindow_of_fraction (p : Exponent) (hp : p.val≠⊤) (k j : ℕ) (hk : 0< k)
    (hkj : k≤ j+1) (x : L p) (φ : L p→L[ℂ]ℂ) (ρ : ℝ) (hρ : 0<ρ)
    (hγ : 2*dyadic (j+1+4)≤ρ/4)
    (hfrac : ∀ h,ρ≤ reachFraction N hN k j h
      (rawDualCoeffs N hN p (j+1+h) φ) (projectionCoords N hN p hp (j+1+h) x)) :
    FixedReachWindow ((powerLimit N hN p hp true)^k) (rawProjection g p hp)
      (fun n=> nodeGamma N hN (s n)) x φ := by
  refine ⟨j+1,(s (j+1)).mu*ρ,mul_pos (s (j+1)).mu_pos hρ,?_⟩
  intro l hl
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le hl
  let v := projectionCoords N hN p hp (j+1+h) x
  let u := rawDualCoeffs N hN p (j+1+h) φ
  obtain ⟨T,hT⟩ := reachTree_exists N hN k j h u v
  obtain ⟨q,B,hB,he,hq⟩ := powerTree_adjoint_limit_approx N hN p hp hk (by omega : k≤(j+1)+1) T
  let D := rawHat g p hp (j+1+h) (rawAdjoint (cellWeight g (j+1+h)) (patchTarget (powerDup N hN) T))
  refine ⟨q,B,D,hB,?_,?_,hq⟩
  · rw [projectionCoords_spec N hN p hp (j+1+h) x]
    change (s (j+1)).mu*ρ≤(φ (rawHat g p hp (j+1+h) _ (rawRealize g p (j+1+h) v))).re
    erw [rawHat_spec g p hp (j+1+h) _ 0 v,rawDual_pair N hN p (j+1+h) φ,
      rawAdjoint_reverse_re _ (cellWeight_pos g (j+1+h))]
    exact (mul_le_mul_of_nonneg_left (hfrac h) (s (j+1)).mu_pos.le).trans hT
  · calc
      ‖D-B‖≤(s (j+1)).mu*(2*dyadic (j+1+4)) := he
      _ ≤ (s (j+1)).mu*(ρ/4) := mul_le_mul_of_nonneg_left hγ (s (j+1)).mu_pos.le
      _ = _ := by ring

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalJetCompact.lean -/

/-! A uniform compact-parameter estimate for the stable nonlinear patch.
The small eta is selected before the coefficient vector, on a true finite
compact ball. No assumption of a common scalar convergence radius is made.
Uncompiled proof scripts. -/
noncomputable section
open Polynomial
open scoped Matrix BigOperators
namespace PositiveInvariantSubspace.LJW

/-- Uniform continuity in the one perturbation variable on a bounded compact
parameter set, measured in the actual weighted endpoint bound. -/
theorem uniform_entry_patch {Z ι : Type*} [NormedAddCommGroup Z] [ProperSpace Z]
    [Fintype ι] [DecidableEq ι] (F : ℝ×Z→Matrix ι ι ℂ) (hF : JetMatrixContinuous F)
    (w : ι→ℝ) (ω C γ : ℝ) (hω : 0<ω) (hw : ∀ i,ω≤ w i) (hγ : 0<γ) :
    ∃ δ : ℝ,0<δ ∧ ∀ x : Z,‖x‖≤ C→∀ η : ℝ,0≤η→η≤δ→
      EndpointBound w (F (η,x)-F (0,x)) γ := by
  classical
  let G : ℝ×Z→ℝ := fun x=>∑ i : ι,∑ j : ι,‖F x i j-F (0,x.2) i j‖
  have hG : Continuous G := by
    unfold G
    apply continuous_finset_sum _
    intro i _
    apply continuous_finset_sum _
    intro j _
    exact ((hF i j).sub ((hF i j).comp (continuous_const.prodMk continuous_snd))).norm
  let Cw := max (Fintype.card ι:ℝ) ((∑ i,w i)/ω)
  have hCw : 0≤ Cw := (Nat.cast_nonneg _).trans (le_max_left _ _)
  let e := γ/(Cw+1)
  have he : 0< e := div_pos hγ (by linarith)
  let ρ := max 1 C
  let S : Set (ℝ×Z) := Metric.closedBall 0 ρ
  have hc : IsCompact S := isCompact_closedBall 0 ρ
  obtain ⟨r,hr,hGδ⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hG.continuousOn) e he
  let δ := min 1 (r/2)
  have hδ : 0<δ := lt_min zero_lt_one (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro x hx η hη hηδ
  have hη1 : η≤1 := hηδ.trans (min_le_left _ _)
  have hxρ : ‖x‖≤ρ := hx.trans (le_max_right _ _)
  have hηS : (η,x)∈S := by
    change dist ((η,x):ℝ×Z) 0≤ρ
    rw [dist_zero_right,Prod.norm_def,Real.norm_of_nonneg hη]
    exact max_le (hη1.trans (le_max_left _ _)) hxρ
  have h0S : (0,x)∈S := by
    change dist ((0,x):ℝ×Z) 0≤ρ
    rw [dist_zero_right,Prod.norm_def,norm_zero]
    exact max_le (zero_le_one.trans (le_max_left _ _)) hxρ
  have hdist : dist ((η,x):ℝ×Z) (0,x)< r := by
    rw [dist_eq_norm,Prod.norm_def]
    simp only [Prod.fst_sub,Prod.snd_sub,sub_zero,sub_self,norm_zero,Real.norm_of_nonneg hη,max_eq_left hη]
    exact (hηδ.trans (min_le_right _ _)).trans_lt (by linarith)
  have hG0 : G (0,x)=0 := by simp [G]
  have hGe := hGδ (η,x) hηS (0,x) h0S hdist
  have hGnon : 0≤ G (η,x) := by unfold G; positivity
  rw [hG0,dist_zero_right,Real.norm_of_nonneg hGnon] at hGe
  have hentries (i j : ι) : ‖(F (η,x)-F (0,x)) i j‖≤ e := by
    change ‖F (η,x) i j-F (0,x) i j‖≤ e
    have h1 := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun j : ι=>‖F (η,x) i j-F (0,x) i j‖) (fun j _=> norm_nonneg _) (Finset.mem_univ j)
    have h2 := Finset.single_le_sum (s:=Finset.univ)
      (f:=fun i : ι=>∑ j : ι,‖F (η,x) i j-F (0,x) i j‖)
      (fun i _=> Finset.sum_nonneg (fun j _=> norm_nonneg _)) (Finset.mem_univ i)
    exact h1.trans (h2.trans hGe.le)
  have hB := endpoint_uniform_entries w ω hω hw _ e he.le hentries
  have heq : e*(Cw+1)=γ := by dsimp [e]; field_simp [show Cw+1≠0 by linarith]
  exact endpoint_mono (fun i=> hω.le.trans (hw i)) hB (by
    change e*Cw≤γ
    nlinarith)

/-- A normalized unit jet parameterized by its coefficients after the
constant term, which is always exactly one. -/
def normalizedJet {D : ℕ} (x : Fin D→ℂ) : JetPoly := 1+X*arrayPolynomial x

@[simp] theorem normalizedJet_const {D : ℕ} (x : Fin D→ℂ) : (normalizedJet x).coeff 0=1 := by
  simp [normalizedJet]

theorem normalizedJet_coeff {D : ℕ} (x : Fin D→ℂ) (n : ℕ) :
    (normalizedJet x).coeff (n+1)=if hn : n< D then x ⟨n,hn⟩ else 0 := by
  rw [normalizedJet,coeff_add,coeff_X_mul,arrayPolynomial_coeff]
  simp [coeff_one]

theorem normalizedJet_continuous {Z : Type*} [TopologicalSpace Z] {D : ℕ}
    {x : Z→Fin D→ℂ} (hx : ∀ i,Continuous (fun z=> x z i)) :
    JetCoeffContinuous (fun z=> normalizedJet (x z)) := by
  intro j
  cases j with
  | zero=> simpa only [normalizedJet_const] using (continuous_const : Continuous (fun _ : Z=>(1:ℂ)))
  | succ n=>
    by_cases hn : n< D
    · simpa only [normalizedJet_coeff,dif_pos hn] using hx ⟨n,hn⟩
    · simpa only [normalizedJet_coeff,dif_neg hn] using (continuous_const : Continuous (fun _ : Z=>(0:ℂ)))

theorem normalizedJet_rep {D : ℕ} (u : JetPoly) (hu : u.coeff 0=1) :
    JetEq D (normalizedJet (fun i : Fin D=> u.coeff (i.val+1))) u := by
  apply (jetEq_iff _ _ _).mpr
  intro j hj
  cases j with
  | zero=> simpa using hu.symm
  | succ n=> simp only [normalizedJet_coeff,dif_pos (show n< D by omega)]

/-- Uniform companion patch with the literal polynomial in the nonlinear
operator. The same eta works for the whole normalized finite jet ball. -/
theorem uniform_nonlinear_companion_patch {m d D k : ℕ} (hm : 2≤ m) (hd : d≤ m)
    (hk : 0< k) (hmk : k∣m-1) (hD : m*d≤ D) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k)
    (t : SquareMatrix d) (ht : t^d=0) (w : Fin m×Fin d→ℝ)
    (ω C γ : ℝ) (hω : 0<ω) (hw : ∀ i,ω≤ w i) (hγ : 0<γ) :
    ∃ δ : ℝ,0<δ ∧ ∀ x : Fin D→ℂ,‖x‖≤ C→∀ η : ℝ,0<η→η≤δ→
      let u := normalizedJet x
      let a := X^k*u
      let c := jetCoordinate k D u
      let b := jetLeftInverse c D
      let q := X*nonlinearTraceRep D k a b (rawSelector m d η)
      X^2∣q ∧ EndpointBound w
        (aeval (aeval (rawCompanion m t η) a) q -
          paddedMatrix (zeroCopy (show 0< m by omega)) ((aeval t a)^2)) γ := by
  let Z := ℝ×(Fin D→ℂ)
  let u : Z→JetPoly := fun x=> normalizedJet x.2
  let a : Z→JetPoly := fun x=> X^k*u x
  let c : Z→JetPoly := fun x=> jetCoordinate k D (u x)
  let b : Z→JetPoly := fun x=> jetLeftInverse (c x) D
  let F : Z→ CompanionMatrix m d := fun x=> stableAveragePatch k ζ t x.1 (a x) (c x) (b x)
  have hu := normalizedJet_continuous (D:=D) (x:=fun x : Z=> x.2) (fun i=> (continuous_apply i).comp continuous_snd)
  have ha := (jetContinuous_const (Z:=Z) (X^k)).mul hu
  have hc := jetCoordinate_continuous k D hu
  have hc0 (x : Z) : (c x).coeff 0=0 := (jetCoordinate_linear k D (u x)).1
  have hb := jetLeftInverse_continuous hc hc0 D
  have hF : JetMatrixContinuous F := stableAveragePatch_continuous hm k ζ t ht continuous_fst ha hc hb hc0
  obtain ⟨δ,hδ,hpatch⟩ := uniform_entry_patch F hF w ω C γ hω hw hγ
  refine ⟨δ,hδ,?_⟩
  intro x hx η hη hηδ
  let U := normalizedJet x
  let A := X^k*U
  let c₀ := jetCoordinate k D U
  let b₀ := jetLeftInverse c₀ D
  have hc₀ := jetCoordinate_linear k D U
  have hb₀ := jetLeftInverse_linear c₀ D
  have ha₀ : A.coeff 0=0 := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp [A,hl,pow_succ,mul_assoc]
  have he : JetEq D (c₀^k) A := jetCoordinate_pow k D hk U (normalizedJet_const x)
  have hcb : JetEq D (c₀.comp b₀) X := jetLeftInverse_right c₀ hc₀.1 hc₀.2 D
  have hsmall := hpatch x hx η hη.le hηδ
  have hz : F (0,x)=paddedMatrix (zeroCopy (show 0< m by omega)) ((aeval t A)^2) :=
    stableAveragePatch_zero (by omega) hk hmk (by have := Nat.mul_le_mul_right d (show 1≤ m by omega); omega) hζ
      t ht A c₀ b₀ ha₀ hc₀.1 hc₀.2 hb₀.1 hb₀.2 hcb he
  have hpos : F (η,x)=aeval (aeval (rawCompanion m t η) A)
      (X*nonlinearTraceRep D k A b₀ (rawSelector m d η)) :=
    stableAveragePatch_positive hm hd hk hmk hD hζ t ht η hη A c₀ b₀ hc₀.1 hc₀.2 hb₀.1 hb₀.2 he
  have hh0 : (rawSelector m d η).coeff 0=0 := by
    apply rawSelector_coeff_zero
    intro j _; omega
  refine ⟨(nonlinearTrace_patch_support D k A b₀ (rawSelector m d η) ha₀ hb₀.1 hh0).1,?_⟩
  rw [hpos,hz] at hsmall
  exact hsmall

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: DescendantDual.lean -/

/-! Direct uniform integrability on actual descendant cells. All dual
coefficients belong to the original continuous functional; no dual
representation or norm convergence of its projections is required.
Uncompiled source. -/
noncomputable section
open MeasureTheory Classical
open scoped BigOperators ENNReal
namespace PositiveInvariantSubspace.LJW

/-- A phase test expressed in the same raw coordinate space as the tower. -/
def rawPhase (g : CellLayout) (p : Exponent) (n : ℕ)
    (J : Finset (Fin ((g).d n))) (φ : L p →L[ℂ] ℂ) : RawVec g n :=
  fun i => if i ∈ J then matchingPhase (φ (rawIndicator p (towerCell g n i))) else 0

theorem rawPhase_value (g : CellLayout) (p : Exponent) (n : ℕ)
    (J : Finset (Fin ((g).d n))) (φ : L p →L[ℂ] ℂ) :
    φ (rawRealize g p n (rawPhase g p n J φ)) =
      ((∑ i ∈ J, ‖φ (rawIndicator p (towerCell g n i))‖ : ℝ) : ℂ) := by
  classical
  unfold rawRealize
  simp only [map_sum, map_smul, smul_eq_mul]
  calc
    _ = ∑ i : Fin ((g).d n), if i∈J then (‖φ (rawIndicator p (towerCell g n i))‖ : ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i∈J <;> simp [rawPhase,hi,matchingPhase_mul]
    _ = _ := by rw [←Finset.sum_filter]; simp [Complex.ofReal_sum]

theorem rawPhase_bound (g : CellLayout) (p : Exponent) (hp : p.val≠⊤)
    (n : ℕ) (J : Finset (Fin ((g).d n))) (φ : L p →L[ℂ] ℂ) :
    ‖rawRealize g p n (rawPhase g p n J φ)‖ ≤
      (∑ i ∈ J, cellWeight g n i) ^ p.val.toReal⁻¹ := by
  classical
  have hr : 0< p.val.toReal := lt_of_lt_of_le zero_lt_one (finiteExponent_ge_one p hp)
  rw [rawRealize_norm g p hp]
  apply Real.rpow_le_rpow (Finset.sum_nonneg (fun i _ =>
    mul_nonneg (cellWeight_pos g n i).le (Real.rpow_nonneg (norm_nonneg _) _))) _
    (inv_nonneg.mpr hr.le)
  calc
    _ ≤ ∑ i : Fin ((g).d n), if i∈J then cellWeight g n i else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i∈J
      · rw [rawPhase,if_pos hi,if_pos hi]
        have h := Real.rpow_le_rpow (norm_nonneg _) (matchingPhase_norm (φ (rawIndicator p (towerCell g n i)))) hr.le
        rw [Real.one_rpow] at h
        simpa using mul_le_mul_of_nonneg_left h (cellWeight_pos g n i).le
      · simp [rawPhase,hi,Real.zero_rpow hr.ne']
    _ = _ := by rw [←Finset.sum_filter]; simp

/-- Direct support-size estimate, including p=1. -/
theorem rawPhase_support_bound (g : CellLayout) (p : Exponent) (hp : p.val≠⊤)
    (n : ℕ) (J : Finset (Fin ((g).d n))) (φ : L p →L[ℂ] ℂ) (hφ : ‖φ‖≤1) :
    (∑ i ∈ J, ‖φ (rawIndicator p (towerCell g n i))‖) ≤
      (∑ i ∈ J, cellWeight g n i) ^ p.val.toReal⁻¹ := by
  have hsum : 0≤∑ i ∈ J, ‖φ (rawIndicator p (towerCell g n i))‖ :=
    Finset.sum_nonneg (fun _ _=> norm_nonneg _)
  calc
    _ = ‖φ (rawRealize g p n (rawPhase g p n J φ))‖ := by
      rw [rawPhase_value,Complex.norm_real,Real.norm_of_nonneg hsum]
    _ ≤ ‖φ‖ * ‖rawRealize g p n (rawPhase g p n J φ)‖ := φ.le_opNorm _
    _ ≤ _ := (mul_le_of_le_one_left (norm_nonneg _) hφ).trans (rawPhase_bound g p hp n J φ)

variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN

theorem rawDual_weight_norm (p : Exponent) (n : ℕ) (φ : L p→L[ℂ]ℂ) (i : Fin ((g).d n)) :
    cellWeight g n i * ‖rawDualCoeffs N hN p n φ i‖ =
      ‖φ (rawIndicator p (towerCell g n i))‖ := by
  rw [rawDualCoeffs,norm_div,norm_star,Complex.norm_real,Real.norm_of_nonneg (cellWeight_pos g n i).le]
  field_simp [(cellWeight_pos g n i).ne']
  <;> ring

/-- The mass of the dual coefficients on a selected family of whole copies
is bounded by the p-root of its probability, independently of the late level. -/
theorem descendantDual_support (p : Exponent) (hp : p.val≠⊤) (n h : ℕ)
    (φ : L p→L[ℂ]ℂ) (hφ : ‖φ‖≤1) (J : Finset (CopyWord h)) :
    (∑ s ∈ J, copyWeight h * rawL1 (cellWeight g n)
      (descendantVec g n h s (rawDualCoeffs N hN p (n+h) φ))) ≤
      (∑ s ∈ J, copyWeight h) ^ p.val.toReal⁻¹ := by
  classical
  rw [←selectedDescendants_l1]
  simp_rw [rawDual_weight_norm]
  refine (rawPhase_support_bound g p hp (n+h) (selectedDescendants g n h J) φ hφ).trans ?_
  exact Real.rpow_le_rpow (Finset.sum_nonneg (fun i _=>(cellWeight_pos g (n+h) i).le))
    (selectedDescendants_weight g n h J) (inv_nonneg.mpr (by linarith [finiteExponent_ge_one p hp]))

theorem descendantDual_mean (p : Exponent) (hp : p.val≠⊤) (n h : ℕ)
    (φ : L p→L[ℂ]ℂ) (hφ : ‖φ‖≤1) :
    (∑ s : CopyWord h, copyWeight h * rawL1 (cellWeight g n)
      (descendantVec g n h s (rawDualCoeffs N hN p (n+h) φ))) ≤ 1 := by
  simpa only [copyWeight_sum,Real.one_rpow] using descendantDual_support N hN p hp n h φ hφ Finset.univ

/-- For any vector supported in a fixed base stage, its pairing with the
late functional coefficients is exactly the weighted sum over descendants.
Fresh cells contribute zero, including at p=1. -/
theorem descendantDual_pair (p : Exponent) (n h : ℕ) (φ : L p→L[ℂ]ℂ) (v : RawVec g n) :
    φ (rawRealize g p n v) = ∑ s : CopyWord h, (copyWeight h : ℂ) *
      rawPair (cellWeight g n) v (descendantVec g n h s (rawDualCoeffs N hN p (n+h) φ)) := by
  classical
  rw [←rawAscend_realize g p n h v,rawDual_pair N hN p (n+h)]
  unfold rawPair
  let J := selectedDescendants g n h Finset.univ
  rw [←Finset.sum_subset (Finset.subset_univ J) (fun i _ hi => by
    rw [rawAscend_outside g n h v i hi,mul_zero,zero_mul])]
  rw [selectedDescendants_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [descendant_weight,rawAscend_descendant]
  simp only [descendantVec,Complex.ofReal_mul]
  ring

/-- Pointwise bounded base step yields an absolute pairing bound by the
mean descendant L1 coefficient norm. The same proof works for a masked
base step, with weights restricted to its mask. -/
def maskedL1 {d : ℕ} (w : Fin d→ℝ) (J : Finset (Fin d)) (u : Fin d→ℂ) : ℝ :=
  ∑ i ∈ J, w i * ‖u i‖

theorem maskedL1_nonneg {d : ℕ} (w : Fin d→ℝ) (J : Finset (Fin d)) (u : Fin d→ℂ)
    (hw : ∀ i,0≤ w i) : 0≤ maskedL1 w J u :=
  Finset.sum_nonneg (fun i _=> mul_nonneg (hw i) (norm_nonneg _))

theorem maskedL1_le {d : ℕ} (w : Fin d→ℝ) (J : Finset (Fin d)) (u : Fin d→ℂ)
    (hw : ∀ i,0≤ w i) : maskedL1 w J u≤ rawL1 w u :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=> mul_nonneg (hw i) (norm_nonneg _))

theorem rawPair_mask_bound {d : ℕ} (w : Fin d→ℝ) (J : Finset (Fin d)) (v u : Fin d→ℂ)
    (C : ℝ) (hw : ∀ i,0≤ w i) (hv : ∀ i,‖v i‖≤ C) (hz : ∀ i∉J,v i=0) :
    ‖rawPair w v u‖≤ C*maskedL1 w J u := by
  classical
  unfold rawPair maskedL1
  rw [←Finset.sum_subset (Finset.subset_univ J) (fun i _ hi=> by rw [hz i hi,mul_zero,zero_mul])]
  calc
    _ ≤ ∑ i ∈ J, ‖(w i:ℂ)*v i*star (u i)‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul,norm_mul,norm_star,Complex.norm_real,Real.norm_of_nonneg (hw i)]
      calc
        _ ≤ (w i*C)*‖u i‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hv i) (hw i)) (norm_nonneg _)
        _ = _ := by ring

theorem descendantDual_mask_mean (p : Exponent) (n h : ℕ) (φ : L p→L[ℂ]ℂ)
    (v : RawVec g n) (J : Finset (Fin ((g).d n))) (C : ℝ)
    (hC : 0≤ C) (hv : ∀ i,‖v i‖≤ C) (hz : ∀ i∉J,v i=0) :
    ‖φ (rawRealize g p n v)‖ ≤ C * ∑ s : CopyWord h, copyWeight h *
      maskedL1 (cellWeight g n) J (descendantVec g n h s (rawDualCoeffs N hN p (n+h) φ)) := by
  rw [descendantDual_pair N hN p n h φ v,Finset.mul_sum]
  calc
    _ ≤ ∑ s : CopyWord h, ‖(copyWeight h:ℂ) * rawPair (cellWeight g n) v
      (descendantVec g n h s (rawDualCoeffs N hN p (n+h) φ))‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro s _
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (copyWeight_pos h).le]
      calc
        _ ≤ copyWeight h * (C * maskedL1 (cellWeight g n) J _) :=
          mul_le_mul_of_nonneg_left (rawPair_mask_bound _ _ _ _ _ (fun i=>(cellWeight_pos g n i).le) hv hz) (copyWeight_pos h).le
        _ = _ := by ring

/-- Uniformly positive fraction of output-useful descendants, for any fixed
masked witness whose value under the original functional is bounded below.
The cutoff is independent of the late stage. -/
theorem descendantDual_good (p : Exponent) (hp : p.val≠⊤) (n h : ℕ)
    (φ : L p→L[ℂ]ℂ) (hφ : ‖φ‖≤1) (v : RawVec g n) (J : Finset (Fin ((g).d n)))
    (C α M : ℝ) (hC : 0< C) (hα : 0<α) (hM : 0< M)
    (hv : ∀ i,‖v i‖≤ C) (hz : ∀ i∉J,v i=0)
    (hvalue : C*α≤‖φ (rawRealize g p n v)‖)
    (hcut : (1/M)^p.val.toReal⁻¹≤α/4) :
    let u := fun s => descendantVec g n h s (rawDualCoeffs N hN p (n+h) φ)
    α/(2*M) ≤ ∑ s : CopyWord h,
      if rawL1 (cellWeight g n) (u s)≤ M ∧ α/4≤ maskedL1 (cellWeight g n) J (u s)
      then copyWeight h else 0 := by
  classical
  dsimp only
  let u := fun s => descendantVec g n h s (rawDualCoeffs N hN p (n+h) φ)
  let a := fun s => maskedL1 (cellWeight g n) J (u s)
  let b := fun s => rawL1 (cellWeight g n) (u s)
  let F := fun t : ℝ => (max 0 t)^p.val.toReal⁻¹
  have hmean : α≤∑ s, copyWeight h*a s :=
    (mul_le_mul_iff_right₀ hC).mp (hvalue.trans (descendantDual_mask_mean N hN p n h φ v J C hC.le hv hz))
  refine good_mass_of_support_bound (fun _ : CopyWord h=> copyWeight h) a b F α M
    (fun _=>(copyWeight_pos h).le) (copyWeight_sum h)
    (fun s=> maskedL1_le _ _ _ (fun i=>(cellWeight_pos g n i).le))
    (fun s=> maskedL1_nonneg _ _ _ (fun i=>(cellWeight_pos g n i).le)) hα hM hmean
    (descendantDual_mean N hN p hp n h φ hφ) ?_ ?_ ?_
  · intro x y hxy
    exact Real.rpow_le_rpow (le_max_left _ _) (max_le_max_left _ hxy)
      (inv_nonneg.mpr (by linarith [finiteExponent_ge_one p hp]))
  · intro I
    unfold F
    rw [max_eq_right (Finset.sum_nonneg (fun _ _=>(copyWeight_pos h).le))]
    exact descendantDual_support N hN p hp n h φ hφ I
  · unfold F
    rw [max_eq_right (div_nonneg zero_le_one hM.le)]
    exact hcut

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalTwoCopyPatch.lean -/

/-! Transport the compact nonlinear companion patch to the actual two-copy
separator geometry, including the exact zero on the old block. Uncompiled. -/
noncomputable section
open Polynomial
open scoped Matrix BigOperators
namespace PositiveInvariantSubspace.LJW

theorem nonlinearTrace_old_zero {D k m d : ℕ} (hm : 2≤ m) (hd : d≤ m) (hk : 0< k)
    (hD : d≤ D) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k) (t : SquareMatrix d) (ht : t^d=0)
    (η : ℝ) (a c b : JetPoly) (ha0 : a.coeff 0=0) (hc0 : c.coeff 0=0)
    (hc1 : c.coeff 1=1) (hb0 : b.coeff 0=0) (hb1 : b.coeff 1=1)
    (ha : JetEq D (c^k) a) :
    aeval (aeval t a) (X*nonlinearTraceRep D k a b (rawSelector m d η))=0 := by
  let h := rawSelector m d η
  have hp (i : ℕ) : aeval t (a.comp (h.comp (jetBranch c b (ζ^i))))=0 := by
    rw [aeval_comp,oldBlock_branch_zero hm hd t ht η _ (jetBranch_linear c b hc0 hc1 hb0 hb1 _).1]
    obtain ⟨p,hp⟩ := Polynomial.X_dvd_iff.mpr ha0
    rw [hp,map_mul,aeval_X,zero_mul]
  have he : aeval t (nonlinearTrace k ζ a c b h)=0 := by
    unfold nonlinearTrace
    simp only [map_mul,map_sum,hp,Finset.sum_const_zero,mul_zero]
  have hr := (nonlinearTrace_rep hk hζ a c b h hc0 ha).eval t (pow_eq_zero_of_le hD ht)
  rw [aeval_comp,he] at hr
  rw [map_mul,←hr,mul_zero]

/-- The right-hand patch estimate on the full weighted space. Inactive
coordinates do not contribute an extra factor to the endpoint bound. -/
theorem uniform_nonlinear_twoCopy_patch {D d m k : ℕ} (e : Fin d↪Fin D) (f : Fin (d*m)↪Fin D)
    (hsep : ∀ i j,e i≠f j) (hm : 2≤ m) (hd : d≤ m) (hk : 0< k) (hmk : k∣m-1)
    (hD : m*d≤ D) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k) (t : SquareMatrix d) (ht : t^d=0)
    (w : Fin D→ℝ) (ω C γ : ℝ) (hω : 0<ω) (hw : ∀ i,ω≤ w i) (hγ : 0<γ) :
    ∃ δ : ℝ,0<δ ∧ ∀ x : Fin D→ℂ,‖x‖≤ C→∀ η : ℝ,0<η→η≤δ→
      let u := normalizedJet x
      let a := X^k*u
      let c := jetCoordinate k D u
      let b := jetLeftInverse c D
      let q := X*nonlinearTraceRep D k a b (rawSelector m d η)
      X^2∣q ∧ EndpointBound w
        (aeval (aeval (companionBase e f t η) a) q-
          paddedMatrix (plusCopy f (show 0< m by omega)) ((aeval t a)^2)) γ := by
  let wr : Fin m×Fin d→ℝ := fun i=> w (f (companionOrder m d i))
  obtain ⟨δ,hδ,hpatch⟩ := uniform_nonlinear_companion_patch hm hd hk hmk hD hζ t ht wr ω C γ
    hω (fun i=> hw _) hγ
  refine ⟨δ,hδ,?_⟩
  intro x hx η hη hηδ
  let u := normalizedJet x
  let a := X^k*u
  let c := jetCoordinate k D u
  let b := jetLeftInverse c D
  let q := X*nonlinearTraceRep D k a b (rawSelector m d η)
  obtain ⟨hq,hB⟩ := hpatch x hx η hη hηδ
  have hq0 : q.coeff 0=0 := by
    simp [q]
  have ha0 : a.coeff 0=0 := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp [a,hn,pow_succ,mul_assoc]
  have hc := jetCoordinate_linear k D u
  have hb := jetLeftInverse_linear c D
  have ha : JetEq D (c^k) a := jetCoordinate_pow k D hk u (normalizedJet_const x)
  have hzero := nonlinearTrace_old_zero hm hd hk (by have := Nat.mul_le_mul_right d (show 1≤ m by omega); omega)
    hζ t ht η a c b ha0 hc.1 hc.2 hb.1 hb.2 ha
  have hcomp0 : (q.comp a).coeff 0=0 := by rw [comp_coeff_zero _ _ ha0,hq0]
  let B := rawCompanion m t η
  let E := paddedMatrix (zeroCopy (d:=d) (show 0< m by omega)) ((aeval t a)^2)
  have hTrans := transported_endpoint (companionOrder m d) (fun i=> w (f i)) _ γ hB
  have hPad := paddedMatrix_endpoint f w (fun i=> hω.le.trans (hw i)) _ γ hTrans
  have hTsub : transported (companionOrder m d) (aeval (aeval B a) q-E)=
      aeval (aeval (orderedCompanion m t η) a) q-
        paddedMatrix (firstCopy (show 0< m by omega)) ((aeval t a)^2) := by
    have hs : transported (companionOrder m d) (aeval (aeval B a) q-E)=
        transported (companionOrder m d) (aeval (aeval B a) q)-transported (companionOrder m d) E := by rfl
    rw [hs,transported_aeval,transported_aeval]
    unfold E
    rw [transported_paddedMatrix]
    rfl
  change EndpointBound w (paddedMatrix f (transported (companionOrder m d) (aeval (aeval B a) q-E))) γ at hPad
  rw [hTsub,paddedMatrix_sub,paddedMatrix_comp] at hPad
  refine ⟨hq,?_⟩
  rw [←aeval_comp,companionBase,paddedPair_eval e f hsep _ _ _ hcomp0,aeval_comp,aeval_comp,hzero,paddedMatrix_zero,zero_add]
  exact hPad

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: HalfProbe.lean -/

/-! A simpler direct-dual late-stage probe. Instead of Rademacher weak
convergence, decompose a bounded old step by the first occurrence of a
specified half. The residual has exponentially decreasing Lp norm.
The number of stages required is independent of the starting stage.
This works at p=1, and for either orientation of the Reach gadget.
Uncompiled source. -/
noncomputable section
open MeasureTheory Classical Filter
open scoped BigOperators Topology
namespace PositiveInvariantSubspace.LJW

def halfEmbedding (g : CellLayout) (n : ℕ) (b : Bool) : Fin (g.d n) ↪ Fin (g.d (n+1)) where
  toFun i := g.slots n (.inl (i,b))
  inj' := by intro i j h; exact congrArg Prod.fst (Sum.inl.inj ((g.slots n).injective h))

def halfCells (g : CellLayout) (n : ℕ) (b : Bool) : Finset (Fin (g.d (n+1))) :=
  Finset.univ.map (halfEmbedding g n b)

def rawHalf (g : CellLayout) (n : ℕ) (b : Bool) (v : RawVec g n) : RawVec g (n+1) :=
  fun j => match (g.slots n).symm j with
    | .inl (i,c) => if c=b then v i else 0
    | .inr _ => 0

@[simp] theorem rawHalf_old (g : CellLayout) (n : ℕ) (b c : Bool) (v : RawVec g n) (i : Fin (g.d n)) :
    rawHalf g n b v (g.slots n (.inl (i,c))) = if c=b then v i else 0 := by simp [rawHalf]

@[simp] theorem rawHalf_fresh (g : CellLayout) (n : ℕ) (b : Bool) (v : RawVec g n) (i : Fin (g.extra n)) :
    rawHalf g n b v (g.slots n (.inr i)) = 0 := by simp [rawHalf]

theorem rawHalf_support (g : CellLayout) (n : ℕ) (b : Bool) (v : RawVec g n) (i : Fin (g.d (n+1)))
    (hi : i∉halfCells g n b) : rawHalf g n b v i=0 := by
  obtain ⟨j,rfl⟩ := (g.slots n).surjective i
  rcases j with ⟨j,c⟩ | j
  · by_cases he : c=b
    · subst c
      exfalso
      exact hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    · simp [he]
  · simp

theorem rawHalf_bound (g : CellLayout) (n : ℕ) (b : Bool) (v : RawVec g n) (C : ℝ)
    (hC : 0≤ C) (hv : ∀ i,‖v i‖≤ C) : ∀ i,‖rawHalf g n b v i‖≤ C := by
  intro i
  obtain ⟨s,rfl⟩ := (g.slots n).surjective i
  rcases s with ⟨j,c⟩ | j
  · by_cases he : c=b <;> simp [he,hv,hC]
  · simp [hC]

theorem rawHalf_add (g : CellLayout) (n : ℕ) (b : Bool) (v : RawVec g n) :
    rawHalf g n b v + rawHalf g n (!b) v = rawInclusion g n v := by
  funext i
  obtain ⟨s,rfl⟩ := (g.slots n).surjective i
  rcases s with ⟨j,c⟩ | j
  · cases b <;> cases c <;> simp [rawInclusion,duplicateVector]
  · simp [rawInclusion,duplicateVector]

theorem rawHalf_realize_add (g : CellLayout) (p : Exponent) (n : ℕ) (b : Bool) (v : RawVec g n) :
    rawRealize g p (n+1) (rawHalf g n b v) + rawRealize g p (n+1) (rawHalf g n (!b) v) = rawRealize g p n v := by
  change rawLinear g p (n+1) (rawHalf g n b v)+rawLinear g p (n+1) (rawHalf g n (!b) v)=_
  rw [←map_add,rawHalf_add]
  exact rawRealize_inclusion g p n v

theorem rawHalf_moment (g : CellLayout) (n : ℕ) (b : Bool) (v : RawVec g n) (r : ℝ) (hr : 0< r) :
    (∑ i,cellWeight g (n+1) i*‖rawHalf g n b v i‖^r) =
      (∑ i,cellWeight g n i*‖v i‖^r)/2 := by
  classical
  rw [←(g.slots n).sum_comp (fun i=> cellWeight g (n+1) i*‖rawHalf g n b v i‖^r)]
  cases b <;> simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
    cellWeight_old,rawHalf_old,rawHalf_fresh,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,
    norm_zero,Real.zero_rpow hr.ne',mul_zero,zero_add,add_zero,Finset.sum_const_zero]
  all_goals
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    ring

def halfNormFactor (p : Exponent) : ℝ := (1/2:ℝ)^p.val.toReal⁻¹

theorem halfNormFactor_pos (p : Exponent) : 0< halfNormFactor p := by
  unfold halfNormFactor
  positivity

theorem halfNormFactor_lt_one (p : Exponent) (hp : p.val≠⊤) : halfNormFactor p<1 := by
  unfold halfNormFactor
  calc
    _ < (1:ℝ)^p.val.toReal⁻¹ := Real.rpow_lt_rpow (by norm_num) (by norm_num)
      (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (finiteExponent_ge_one p hp)))
    _ = _ := Real.one_rpow _

theorem rawHalf_norm (g : CellLayout) (p : Exponent) (hp : p.val≠⊤) (n : ℕ) (b : Bool) (v : RawVec g n) :
    ‖rawRealize g p (n+1) (rawHalf g n b v)‖=halfNormFactor p*‖rawRealize g p n v‖ := by
  have hr : 0< p.val.toReal := lt_of_lt_of_le zero_lt_one (finiteExponent_ge_one p hp)
  rw [rawRealize_norm g p hp,rawRealize_norm g p hp,rawHalf_moment g n b v _ hr,halfNormFactor]
  rw [show (∑ i,cellWeight g n i*‖v i‖^p.val.toReal)/2 =
    (1/2:ℝ)*(∑ i,cellWeight g n i*‖v i‖^p.val.toReal) by ring]
  exact Real.mul_rpow (by norm_num) (Finset.sum_nonneg (fun i _=> mul_nonneg (cellWeight_pos g n i).le (Real.rpow_nonneg (norm_nonneg _) _)))

/-- Retain the opposite half at each step until the first desired half. -/
def waitingHalf (g : CellLayout) (n : ℕ) (b : Bool) : (h : ℕ)→RawVec g n→RawVec g (n+h)
  | 0,v => v
  | h+1,v => rawHalf g (n+h) (!b) (waitingHalf g n b h v)

def firstHalf (g : CellLayout) (n : ℕ) (b : Bool) (h : ℕ) (v : RawVec g n) : RawVec g (n+h+1) :=
  rawHalf g (n+h) b (waitingHalf g n b h v)

theorem waitingHalf_norm (g : CellLayout) (p : Exponent) (hp : p.val≠⊤) (n : ℕ) (b : Bool) (h : ℕ) (v : RawVec g n) :
    ‖rawRealize g p (n+h) (waitingHalf g n b h v)‖=halfNormFactor p^h*‖rawRealize g p n v‖ := by
  induction h with
  | zero => simp [waitingHalf]
  | succ h ih =>
    change ‖rawRealize g p (n+h+1) (rawHalf g (n+h) (!b) (waitingHalf g n b h v))‖ = _
    rw [rawHalf_norm g p hp,ih,pow_succ]
    ring

theorem waitingHalf_bound (g : CellLayout) (n : ℕ) (b : Bool) (h : ℕ) (v : RawVec g n) (C : ℝ)
    (hC : 0≤ C) (hv : ∀ i,‖v i‖≤ C) : ∀ i,‖waitingHalf g n b h v i‖≤ C := by
  induction h with
  | zero => exact hv
  | succ h ih => exact rawHalf_bound g (n+h) (!b) _ C hC ih

theorem firstHalf_bound (g : CellLayout) (n : ℕ) (b : Bool) (h : ℕ) (v : RawVec g n) (C : ℝ)
    (hC : 0≤ C) (hv : ∀ i,‖v i‖≤ C) : ∀ i,‖firstHalf g n b h v i‖≤ C :=
  rawHalf_bound g (n+h) b _ C hC (waitingHalf_bound g n b h v C hC hv)

theorem firstHalf_support (g : CellLayout) (n : ℕ) (b : Bool) (h : ℕ) (v : RawVec g n) :
    ∀ i,i∉halfCells g (n+h) b→firstHalf g n b h v i=0 := rawHalf_support g (n+h) b _

/-- Telescoping identity: all of the original step is accounted for. -/
theorem firstHalf_decomposition (g : CellLayout) (p : Exponent) (n : ℕ) (b : Bool) (K : ℕ) (v : RawVec g n) :
    (∑ h ∈ Finset.range K, rawRealize g p (n+h+1) (firstHalf g n b h v))+
      rawRealize g p (n+K) (waitingHalf g n b K v)=rawRealize g p n v := by
  induction K with
  | zero => simp [waitingHalf]
  | succ K ih =>
    rw [Finset.sum_range_succ,add_assoc]
    change (∑ h∈Finset.range K,rawRealize g p (n+h+1) (firstHalf g n b h v))+
      (rawRealize g p (n+K+1) (rawHalf g (n+K) b (waitingHalf g n b K v))+
       rawRealize g p (n+K+1) (rawHalf g (n+K) (!b) (waitingHalf g n b K v))) = _
    rw [rawHalf_realize_add]
    exact ih

/-- Pick a nonzero functional value on an actual coarse step, by density. -/
theorem exists_raw_probe (g : CellLayout) (p : Exponent) (hp : p.val≠⊤) (φ : L p→L[ℂ]ℂ) (hφ : φ≠0) :
    ∃ (n : ℕ) (v : RawVec g n), φ (rawRealize g p n v)≠0 := by
  classical
  by_contra! h
  apply hφ
  ext x
  change φ x=0
  apply (rawLevels_dense g p hp).induction (P:=fun y=>φ y=0) _ (isClosed_eq (by fun_prop) continuous_const)
  intro y hy
  obtain ⟨n,v,rfl⟩ := Set.mem_iUnion.mp hy
  exact h n v

/-- A finite first-hit window must contain a useful late half. The threshold
only depends on the original probe and K, not the starting stage or later
number of descendants. -/
theorem firstHalf_exists_large (g : CellLayout) (p : Exponent) (hp : p.val≠⊤)
    (n : ℕ) (b : Bool) (v : RawVec g n) (φ : L p→L[ℂ]ℂ) (hφ : ‖φ‖≤1)
    (c : ℝ) (hc : 0< c) (hv : c≤‖φ (rawRealize g p n v)‖)
    (K : ℕ) (hK : 0< K) (hsmall : halfNormFactor p^K*‖rawRealize g p n v‖≤ c/2) :
    ∃ h< K, c/(2*(K:ℝ))≤‖φ (rawRealize g p (n+h+1) (firstHalf g n b h v))‖ := by
  classical
  have hKr : 0<(K:ℝ) := by exact_mod_cast hK
  by_contra! hn
  let a (h : ℕ) := φ (rawRealize g p (n+h+1) (firstHalf g n b h v))
  let z := φ (rawRealize g p (n+K) (waitingHalf g n b K v))
  have hz : ‖z‖≤ c/2 := by
    calc
      _ ≤ ‖φ‖*‖rawRealize g p (n+K) (waitingHalf g n b K v)‖ := φ.le_opNorm _
      _ ≤ ‖rawRealize g p (n+K) (waitingHalf g n b K v)‖ := mul_le_of_le_one_left (norm_nonneg _) hφ
      _ ≤ c/2 := by rw [waitingHalf_norm g p hp]; exact hsmall
  have he : (∑ h∈Finset.range K,a h)+z=φ (rawRealize g p n v) := by
    have hh := congrArg φ (firstHalf_decomposition g p n b K v)
    simpa only [map_add,map_sum,a,z] using hh
  have hsum : (∑ h∈Finset.range K,‖a h‖)< c/2 := by
    calc
      _ < ∑ h∈Finset.range K,c/(2*(K:ℝ)) := by
        apply Finset.sum_lt_sum_of_nonempty
        · exact ⟨0, Finset.mem_range.mpr hK⟩
        · intro h hh
          exact hn h (Finset.mem_range.mp hh)
      _ = c/2 := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        field_simp [hKr.ne']
  have hnorm : ‖φ (rawRealize g p n v)‖≤(∑ h∈Finset.range K,‖a h‖)+‖z‖ := by
    rw [←he]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)
  linarith

/-- The actual late-half probe for arbitrary continuous functionals on every
finite Lp, with uniform constants chosen BEFORE the starting stage.
This replaces the unformalized Rademacher convergence requirement. -/
theorem uniform_late_half_probe (g : CellLayout) (p : Exponent) (hp : p.val≠⊤)
    (φ : L p→L[ℂ]ℂ) (hφ : ‖φ‖=1) (b : Bool) :
    ∃ (C α : ℝ),0< C ∧ 0<α ∧ ∀ n0 : ℕ,∃ n≥ n0,∃ v : RawVec g (n+1),
      (∀ i,‖v i‖≤ C) ∧ (∀ i,i∉halfCells g n b→v i=0) ∧ α*C≤‖φ (rawRealize g p (n+1) v)‖ := by
  classical
  have hne : φ≠0 := by intro he; rw [he,norm_zero] at hφ; norm_num at hφ
  obtain ⟨m,u,hu⟩ := exists_raw_probe g p hp φ hne
  let c := ‖φ (rawRealize g p m u)‖
  have hc : 0< c := norm_pos_iff.mpr hu
  let C : ℝ := 1+∑ i,‖u i‖
  have hC : 0< C := by unfold C; positivity
  have hbound (i : Fin (g.d m)) : ‖u i‖≤ C := by
    have hs := Finset.single_le_sum (f:=fun i=>‖u i‖) (fun i _=> norm_nonneg _) (Finset.mem_univ i)
    unfold C
    linarith
  have ht : Tendsto (fun K : ℕ=> halfNormFactor p^K*‖rawRealize g p m u‖) atTop (𝓝 0) := by
    have hpw := tendsto_pow_atTop_nhds_zero_of_lt_one (halfNormFactor_pos p).le (halfNormFactor_lt_one p hp)
    simpa only [zero_mul] using hpw.mul tendsto_const_nhds
  obtain ⟨K,hK,hsmall⟩ := ((eventually_ge_atTop 1).and (ht.eventually (gt_mem_nhds (by linarith : (0:ℝ)< c/2)))).exists
  let α : ℝ := c/(2*(K:ℝ)*C)
  have hKr : 0<(K:ℝ) := by exact_mod_cast (show 0< K by omega)
  have hα : 0<α := by unfold α; positivity
  refine ⟨C,α,hC,hα,?_⟩
  intro n0
  let h0 := n0
  let n := m+h0
  let v := rawAscend g m h0 u
  have hreal : rawRealize g p n v=rawRealize g p m u := rawAscend_realize g p m h0 u
  have hv (i : Fin (g.d n)) : ‖v i‖≤ C := by
    by_cases hi : i∈selectedDescendants g m h0 Finset.univ
    · obtain ⟨⟨s,j⟩,_,rfl⟩ := Finset.mem_map.mp hi
      change ‖rawAscend g m h0 u (descendant g m h0 s j)‖≤ C
      rw [rawAscend_descendant]
      exact hbound j
    · change ‖rawAscend g m h0 u i‖≤ C
      rw [rawAscend_outside g m h0 u i hi,norm_zero]
      exact hC.le
  obtain ⟨h,hh,hprobe⟩ := firstHalf_exists_large g p hp n b v φ hφ.le c hc
    (by rw [hreal]) K (by omega) (by rw [hreal]; exact hsmall.le)
  refine ⟨n+h,by dsimp [n,h0];omega,firstHalf g n b h v,
    firstHalf_bound g n b h v C hC.le hv,firstHalf_support g n b h v,?_⟩
  calc
    α*C = c/(2*(K:ℝ)) := by unfold α; field_simp [hC.ne',hKr.ne']
    _ ≤ _ := hprobe

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: DescendantInput.lean -/

/-! Input control on all late descendants, with a fixed early approximation.
All norms are actual probability Lebesgue Lp norms. Uncompiled source. -/
noncomputable section
open MeasureTheory Classical
open scoped BigOperators ENNReal
namespace PositiveInvariantSubspace.LJW

theorem rawL1_nonneg {d : ℕ} (w : Fin d→ℝ) (v : Fin d→ℂ) (hw : ∀ i,0≤ w i) :
    0≤ rawL1 w v := Finset.sum_nonneg (fun i _=> mul_nonneg (hw i) (norm_nonneg _))

theorem rawL1_add_le {d : ℕ} (w : Fin d→ℝ) (v u : Fin d→ℂ) (hw : ∀ i,0≤ w i) :
    rawL1 w (v+u)≤ rawL1 w v+rawL1 w u := by
  unfold rawL1
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.add_apply,←mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw i)

theorem rawL1_triangle_diff {d : ℕ} (w : Fin d→ℝ) (v u : Fin d→ℂ) (hw : ∀ i,0≤ w i) :
    rawL1 w v≤ rawL1 w u+rawL1 w (v-u) := by
  have h := rawL1_add_le w u (v-u) hw
  rw [show u+(v-u)=v by abel] at h
  exact h

theorem rawL1_sub_symm {d : ℕ} (w : Fin d→ℝ) (v u : Fin d→ℂ) :
    rawL1 w (v-u)=rawL1 w (u-v) := by
  unfold rawL1
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.sub_apply,Pi.sub_apply,norm_sub_rev]

/-- Jensen on the actual cells bounds L1 by Lp, including missing mass. -/
theorem rawL1_le_realize_norm (g : CellLayout) (p : Exponent) (hp : p.val≠⊤)
    (n : ℕ) (v : RawVec g n) : rawL1 (cellWeight g n) v≤‖rawRealize g p n v‖ := by
  let r := p.val.toReal
  have hr : 1≤ r := finiteExponent_ge_one p hp
  have hrp : 0< r := by linarith
  have h := subprobability_rpow r hr (cellWeight g n) (fun i=>‖v i‖)
    (fun i=>(cellWeight_pos g n i).le) (fun i=> norm_nonneg _)
    (by rw [cellWeight_sum]; exact (towerCut_bounds n).2.le)
  have hnon := rawL1_nonneg (cellWeight g n) v (fun i=>(cellWeight_pos g n i).le)
  rw [rawRealize_norm g p hp]
  change rawL1 (cellWeight g n) v≤(∑ i, cellWeight g n i*‖v i‖^r)^r⁻¹
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hnon r) h (inv_nonneg.mpr hrp.le)
  rwa [←Real.rpow_mul hnon,mul_inv_cancel₀ hrp.ne',Real.rpow_one] at hroot

theorem rawL1_eq_oneNorm (g : CellLayout) (n : ℕ) (v : RawVec g n) :
    rawL1 (cellWeight g n) v=‖rawRealize g oneExp n v‖ := by
  rw [rawRealize_norm g oneExp (by norm_num [oneExp])]
  simp [oneExp,rawL1]

theorem rawL1_inclusion (g : CellLayout) (n : ℕ) (v : RawVec g n) :
    rawL1 (cellWeight g (n+1)) (rawInclusion g n v)=rawL1 (cellWeight g n) v := by
  rw [rawL1_eq_oneNorm,rawL1_eq_oneNorm,rawRealize_inclusion]

variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN

def copyMask (j : ℕ) (b : Bool) : Finset (Fin ((g).d (j+1))) :=
  Finset.univ.map (if b then stepRight N hN j else stepLeft N hN j)

theorem copyMask_l1 (j : ℕ) (b : Bool) (v : RawVec g (j+1)) :
    maskedL1 (cellWeight g (j+1)) (copyMask N hN j b) v =
      rawL1 (fun i=> cellWeight g (j+1) ((if b then stepRight N hN j else stepLeft N hN j) i))
        (fun i=> v ((if b then stepRight N hN j else stepLeft N hN j) i)) := by
  classical
  unfold maskedL1 copyMask rawL1
  rw [Finset.sum_map]
  rfl

theorem copyMask_inclusion_half (j : ℕ) (b : Bool) (v : RawVec g j) :
    maskedL1 (cellWeight g (j+1)) (copyMask N hN j b) (rawInclusion g j v) =
      rawL1 (cellWeight g j) v/2 := by
  rw [copyMask_l1]
  unfold rawL1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have he : (if b then stepRight N hN j else stepLeft N hN j) i = (g).slots j (.inl (i,b)) := by
    cases b <;> rfl
  dsimp only
  erw [he,cellWeight_old]
  simp only [rawInclusion, Equiv.symm_apply_apply, duplicateVector]
  ring

theorem maskedL1_triangle_diff {d : ℕ} (w : Fin d→ℝ) (J : Finset (Fin d)) (v u : Fin d→ℂ)
    (hw : ∀ i,0≤ w i) : maskedL1 w J v≤ maskedL1 w J u+rawL1 w (v-u) := by
  calc
    _ ≤ maskedL1 w J u+maskedL1 w J (v-u) := by
      unfold maskedL1
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      rw [←mul_add,Pi.sub_apply]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      calc
        ‖v i‖ = ‖u i+(v i-u i)‖ := by congr 1; abel
        _ ≤ ‖u i‖+‖v i-u i‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_right (maskedL1_le _ _ _ hw) _

/-- Each descendant close to the duplicated old approximation passes the
input half of the actual finite test. -/
theorem input_good_copy (p : Exponent) (hp : p.val≠⊤) (j : ℕ) (a : RawVec g j)
    (v : RawVec g (j+1)) (c : ℝ) (hc : 0< c) (hc1 : c≤1)
    (ha : 3*c/4≤ rawL1 (cellWeight g j) a) (haU : rawL1 (cellWeight g j) a≤1+c/4)
    (hv : ‖rawRealize g p (j+1) (v-rawInclusion g j a)‖≤ c/8) :
    rawL1 (cellWeight g (j+1)) v≤2 ∧
    c/4≤ maskedL1 (cellWeight g (j+1)) (copyMask N hN j false) v := by
  let w := cellWeight g (j+1)
  let a' := rawInclusion g j a
  have hdiff : rawL1 w (v-a')≤ c/8 := (rawL1_le_realize_norm g p hp (j+1) _).trans hv
  have hU := rawL1_triangle_diff w v a' (fun i=>(cellWeight_pos g (j+1) i).le)
  have hEq : rawL1 w a'=rawL1 (cellWeight g j) a := rawL1_inclusion g j a
  have hL := maskedL1_triangle_diff w (copyMask N hN j false) a' v
    (fun i=>(cellWeight_pos g (j+1) i).le)
  rw [rawL1_sub_symm w a' v] at hL
  have hhalf : maskedL1 w (copyMask N hN j false) a'=rawL1 (cellWeight g j) a/2 :=
    copyMask_inclusion_half N hN j false a
  constructor <;> linarith

/-- Uniform exceptional fraction for all descendant inputs. The error is
measured once at the fixed earlier stage, not against the late margin. -/
theorem descendantInput_bad (p : Exponent) (hp : p.val≠⊤) (j h : ℕ) (x : L p)
    (a : RawVec g j) (t ε : ℝ) (ht : 0< t)
    (he : ‖x-rawRealize g p j a‖^p.val.toReal≤ t^p.val.toReal*ε) :
    let v := fun s=> descendantVec g (j+1) h s (projectionCoords N hN p hp (j+1+h) x)
    (∑ s : CopyWord h, if t<‖rawRealize g p (j+1) (v s-rawInclusion g j a)‖ then copyWeight h else 0)≤ε := by
  classical
  dsimp only
  let r := p.val.toReal
  have hr : 0< r := lt_of_lt_of_le zero_lt_one (finiteExponent_ge_one p hp)
  let v := fun s=> descendantVec g (j+1) h s (projectionCoords N hN p hp (j+1+h) x)
  let e := fun s=>‖rawRealize g p (j+1) (v s-rawInclusion g j a)‖
  have hmoment := projection_descendant_error N hN p hp (j+1) h x (rawInclusion g j a)
  dsimp only at hmoment
  rw [rawRealize_inclusion] at hmoment
  have hm := weighted_markov (fun _ : CopyWord h=> copyWeight h) (fun s=> e s^r) (t^r) ε
    (fun _=>(copyWeight_pos h).le) (fun _=> Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_pos_of_pos ht _) (hmoment.trans he)
  have hiff (s : CopyWord h) : t^r< e s^r ↔ t< e s :=
    (Real.rpow_lt_rpow_iff ht.le (norm_nonneg _) hr)
  simpa only [hiff] using hm

/-- Exact relation between the recursive fraction and a sum over actual
copy words. This makes the Markov argument applicable to reachFraction. -/
theorem reachFraction_sum (k j h : ℕ) (v u : RawVec g (j+1+h)) :
    reachFraction N hN k j h v u = ∑ s : CopyWord h,
      if CopyPowerTest (K:=stageK j) N (stepLeft N hN j) (stepRight N hN j)
        (cellWeight g (j+1)) (nodeTestLower j) (nodeTestLower j) (nodeTestUpper j) (nodeTestUpper j)
        k (descendantVec g (j+1) h s v) (descendantVec g (j+1) h s u)
      then copyWeight h else 0 := by
  classical
  induction h with
  | zero =>
    letI : Unique (CopyWord 0) := inferInstanceAs (Unique Unit)
    rw [Fintype.sum_unique,reachFraction,show copyWeight 0=1 by simp [copyWeight]]
    rfl
  | succ h ih =>
    rw [reachFraction,ih,ih]
    change _ = ∑ s : CopyWord h × Bool, _
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,copyWeight_succ]
    rw [←Finset.sum_add_distrib,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    have hvec (b : Bool) (w : RawVec g (j+1+(h+1))) :
        descendantVec g (j+1) (h+1) (s,b) w = descendantVec g (j+1) h s (rawChild N hN (j+1+h) b w) := rfl
    erw [hvec true v,hvec true u,hvec false v,hvec false u]
    split_ifs <;> ring

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalJetRep.lean -/

/-! Uniform finite representatives in the nonlinear quotient variable.
The coefficient bound is derived from the actual old triangular matrix,
then transported by its formal change of coordinate. It is not an additional
assumption about the two ideal balls. Uncompiled source. -/
noncomputable section
open Polynomial
open scoped BigOperators Matrix
namespace PositiveInvariantSubspace.LJW

/-- Decimate *after* truncating in the underlying variable. Thus terms with
k*j≥ d are identically zero, including when d≤ k. -/
def formalQuotientRep (d k : ℕ) (p : JetPoly) : JetPoly :=
  jetDecimate d k (rawPowerRep d p)

theorem formalQuotientRep_coeff (d k : ℕ) (p : JetPoly) (j : ℕ) :
    (formalQuotientRep d k p).coeff j=if j< d ∧ k*j< d then p.coeff (k*j) else 0 := by
  rw [formalQuotientRep,jetDecimate_coeff]
  by_cases h : j< d <;> simp [h,rawPowerRep_coeff]

theorem coeff_comp_Xpow_dvd (q : JetPoly) (k j : ℕ) (hk : 0< k) :
    (q.comp (X^k)).coeff (k*j)=q.coeff j := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq=> simp only [add_comp,coeff_add,hp,hq]
  | monomial i z=>
    rw [←C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,←pow_mul]
    by_cases h : i=j
    · subst i; simp [coeff_C_mul_X_pow]
    · have hn : k*j≠k*i := fun he=> h (Nat.eq_of_mul_eq_mul_left hk he.symm)
      simp [coeff_C_mul_X_pow,h,Ne.symm h,hn,hn.symm]

theorem coeff_comp_Xpow_nondvd (q : JetPoly) (k j : ℕ) (hj : ¬k∣j) :
    (q.comp (X^k)).coeff j=0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq=> simp [add_comp,coeff_add,hp,hq]
  | monomial i z=>
    rw [←C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,←pow_mul]
    have h : j≠k*i := fun he=> hj ⟨i,he⟩
    simp [coeff_C_mul_X_pow,h,h.symm]

/-- Recover the reduced quotient polynomial from a congruence in the
straightened coordinate. No inverse coefficient estimate is postulated. -/
theorem formalQuotientRep_congr {d k : ℕ} (hk : 0< k) (p q : JetPoly)
    (h : JetEq d p (q.comp (X^k))) :
    JetEq d ((formalQuotientRep d k p).comp (X^k)) (q.comp (X^k)) := by
  apply (jetEq_iff _ _ _).mpr
  intro n hn
  by_cases hd : k∣n
  · obtain ⟨j,rfl⟩ := hd
    rw [coeff_comp_Xpow_dvd _ _ _ hk,formalQuotientRep_coeff]
    have hj : j≤ k*j := by simpa using Nat.mul_le_mul_right j (show 1≤ k by omega)
    rw [if_pos ⟨hj.trans_lt hn,hn⟩]
    exact (jetEq_iff _ _ _).mp h _ hn
  · rw [coeff_comp_Xpow_nondvd _ _ _ hd,coeff_comp_Xpow_nondvd _ _ _ hd]

theorem formalQuotientRep_support {d k : ℕ} (hk : 0< k) (p q : JetPoly)
    (h : JetEq d p (q.comp (X^k))) (hq : X^2∣q) :
    X^2∣formalQuotientRep d k p := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro j hj
  rw [formalQuotientRep_coeff]
  split
  · rename_i hlow
    rw [(jetEq_iff _ _ _).mp h _ hlow.2,coeff_comp_Xpow_dvd _ _ _ hk]
    exact Polynomial.X_pow_dvd_iff.mp hq j hj
  · rfl

/-- The new representative is still a polynomial in a itself, not an
arbitrary polynomial in the underlying matrix. -/
theorem formalQuotientRep_eval {d k : ℕ} (hk : 0< k) (u : JetPoly)
    (hu : u.coeff 0=1) (p q : JetPoly) (h : JetEq d p (q.comp (X^k*u)))
    (hq : X^2∣q) :
    let a := X^k*u
    let c := jetCoordinate k d u
    let b := jetLeftInverse c d
    let r := formalQuotientRep d k (p.comp b)
    X^2∣r ∧ JetEq d (r.comp a) (q.comp a) := by
  dsimp only
  let a := X^k*u
  let c := jetCoordinate k d u
  let b := jetLeftInverse c d
  let r := formalQuotientRep d k (p.comp b)
  have hc := jetCoordinate_linear k d u
  have hb := jetLeftInverse_linear c d
  have ha : JetEq d (c^k) a := jetCoordinate_pow k d hk u hu
  have hcb : JetEq d (c.comp b) X := jetLeftInverse_right c hc.1 hc.2 d
  have hab : JetEq d (a.comp b) (X^k) :=
    (ha.symm.comp_outer hb.1).trans (by simpa only [pow_comp] using hcb.pow k)
  have hp : JetEq d (p.comp b) (q.comp (X^k)) :=
    (by simpa only [comp_assoc] using h.comp_outer hb.1 : JetEq d (p.comp b) (q.comp (a.comp b))).trans
      (hab.comp_inner q)
  refine ⟨formalQuotientRep_support hk _ _ hp hq,?_⟩
  have hpow : JetEq d ((r.comp (X^k)).comp c) ((q.comp (X^k)).comp c) :=
    (formalQuotientRep_congr hk _ _ hp).comp_outer hc.1
  have hpc : JetEq d (r.comp (c^k)) (q.comp (c^k)) := by
    simpa only [comp_assoc,pow_comp,X_comp] using hpow
  exact ((ha.comp_inner r).symm.trans hpc).trans (ha.comp_inner q)

/-- Finite coefficient arrays and the actual quotient recovery are continuous.
No topology on the ring of all formal power series is needed. -/
theorem jetArrayPolynomial_continuous {Z : Type*} [TopologicalSpace Z] {d : ℕ}
    (x : Z→ Fin d→ℂ) (hx : ∀ i,Continuous (fun z=> x z i)) :
    JetCoeffContinuous (fun z=> arrayPolynomial (x z)) := by
  intro j
  by_cases hj : j< d
  · simpa only [arrayPolynomial_coeff,dif_pos hj] using hx ⟨j,hj⟩
  · simpa only [arrayPolynomial_coeff,dif_neg hj] using (continuous_const : Continuous (fun _ : Z=>(0:ℂ)))

theorem formalQuotientRep_continuous {Z : Type*} [TopologicalSpace Z] (d k : ℕ)
    {p : Z→ JetPoly} (hp : JetCoeffContinuous p) :
    JetCoeffContinuous (fun z=> formalQuotientRep d k (p z)) := by
  intro j
  by_cases hj : j< d ∧ k*j< d
  · simpa only [formalQuotientRep_coeff,if_pos hj] using hp (k*j)
  · simpa only [formalQuotientRep_coeff,if_neg hj] using (continuous_const : Continuous (fun _ : Z=>(0:ℂ)))

/-- Compact bound on the L¹ mass of the first d coefficients of a
coefficientwise continuous polynomial family. -/
theorem uniform_truncated_coeffMass {Z : Type*} [NormedAddCommGroup Z] [ProperSpace Z]
    (C : ℝ) (p : Z→ JetPoly) (hp : JetCoeffContinuous p) (d : ℕ) :
    ∃ M : ℝ,0< M ∧ ∀ x : Z,‖x‖≤ C→ coeffL1 (fun j : Fin d=>(p x).coeff j.val)≤ M := by
  let G : Z→ℝ := fun x=>∑ j : Fin d,‖(p x).coeff j.val‖
  have hG : Continuous G := continuous_finset_sum _ (fun j _=>(hp j.val).norm)
  have hcompact : IsCompact (Metric.closedBall (0:Z) (max C 0)) := isCompact_closedBall _ _
  obtain ⟨M,hM⟩ := hcompact.bddAbove_image hG.continuousOn
  refine ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x hx
  have hx' : x∈Metric.closedBall (0:Z) (max C 0) := by
    change dist x 0≤ max C 0
    rw [dist_zero_right]
    exact hx.trans (le_max_left _ _)
  exact (hM (Set.mem_image_of_mem G hx')).trans (le_max_right _ _)

theorem rawPowerRep_continuous {Z : Type*} [TopologicalSpace Z] (d : ℕ)
    {p : Z→ JetPoly} (hp : JetCoeffContinuous p) :
    JetCoeffContinuous (fun z=> rawPowerRep d (p z)) := by
  intro j
  by_cases hj : j< d
  · simpa only [rawPowerRep_coeff,if_pos hj] using hp j
  · simpa only [rawPowerRep_coeff,if_neg hj] using (continuous_const : Continuous (fun _ : Z=>(0:ℂ)))

/-- Coefficient cost of the truncated actual polynomial is uniformly bounded.
This also bounds perturbation after fixing the positive companion coupling. -/
theorem uniform_truncated_polyCost {Z : Type*} [NormedAddCommGroup Z] [ProperSpace Z]
    (C : ℝ) (p : Z→ JetPoly) (hp : JetCoeffContinuous p) (D : ℕ) :
    ∃ M : ℝ,0< M ∧ ∀ x : Z,‖x‖≤ C→ rawPolyCost (rawPowerRep D (p x))≤ M := by
  obtain ⟨L,hL,hb⟩ := uniform_truncated_coeffMass C p hp D
  refine ⟨1+(D:ℝ)*L,by positivity,?_⟩
  intro x hx
  exact (rawPowerRep_cost_le D (p x)).trans
    ((mul_le_mul_of_nonneg_left (hb x hx) (by positivity : 0≤(D:ℝ))).trans (by linarith))

/-- This is the actual nonlinear ideal ball, with zero constant and linear
coefficient in the quotient variable. -/
def RawFormalBall {d : ℕ} (w : Fin d→ℝ) (t : SquareMatrix d) (a : JetPoly)
    (A : SquareMatrix d) : Prop :=
  EndpointBound w A 1 ∧ ∃ q : JetPoly,X^2∣q ∧ A=aeval (aeval t a) q

/-- Uniformly bounded reduced representatives from the OLD first-column
system. The jet is permitted to vary over the entire compact ball. -/
theorem rawFormalRep_uniform {d D k : ℕ} (hd : 0< d) (hk : 0< k)
    (t : SquareMatrix d) (ht : LowerWidth t 1)
    (hs : ∀ i j : Fin d,i.val=j.val+1→ t i j≠0) (C : ℝ) :
    ∃ M : ℝ,0< M ∧ ∀ (w : Fin d→ℝ) (x : Fin D→ℂ),‖x‖≤ C→
      ∀ A : SquareMatrix d,RawFormalBall w t (X^k*normalizedJet x) A→
      ∃ r : JetPoly,X^2∣r ∧ aeval (aeval t (X^k*normalizedJet x)) r=A ∧
        (∀ j : ℕ,d≤ j→ r.coeff j=0) ∧
        coeffL1 (fun j : Fin d=> r.coeff j.val)≤ M := by
  obtain ⟨C₀,hC₀,hcoeff⟩ := arrayEval_coeff_uniform t hd ht hs
  let Z := (Fin D→ℂ)×(Fin d→ℂ)
  let U : Z→ JetPoly := fun z=> normalizedJet z.1
  let b : Z→ JetPoly := fun z=> jetLeftInverse (jetCoordinate k d (U z)) d
  let P : Z→ JetPoly := fun z=> arrayPolynomial z.2
  let R : Z→ JetPoly := fun z=> formalQuotientRep d k ((P z).comp (b z))
  have hU : JetCoeffContinuous U := normalizedJet_continuous
    (fun i=>(continuous_apply i).comp continuous_fst)
  have hb : JetCoeffContinuous b := jetLeftInverse_continuous
    (jetCoordinate_continuous k d hU) (fun z=>(jetCoordinate_linear k d (U z)).1) d
  have hb0 (z : Z) : (b z).coeff 0=0 := (jetLeftInverse_linear (jetCoordinate k d (U z)) d).1
  have hP : JetCoeffContinuous P := jetArrayPolynomial_continuous _
    (fun i=>(continuous_apply i).comp continuous_snd)
  have hR : JetCoeffContinuous R := formalQuotientRep_continuous d k (hP.comp hb hb0)
  obtain ⟨M,hM,hbound⟩ := uniform_truncated_coeffMass (max C C₀) R hR d
  refine ⟨M,hM,?_⟩
  intro w x hx A hA
  obtain ⟨hAb,q,hq,hAeq⟩ := hA
  let a := X^k*normalizedJet x
  let y : Fin d→ℂ := fun j=>(q.comp a).coeff j.val
  have heval : arrayEval t y=A := by
    unfold y
    rw [arrayEval_trunc t (rawLower_nilpotent t ht) (q.comp a),aeval_comp]
    exact hAeq.symm
  have hy : coeffL1 y≤ C₀ := hcoeff w y (by rw [heval]; exact hAb)
  have hxy : ‖((x,y):Z)‖≤ max C C₀ := by
    rw [Prod.norm_def]
    exact max_le (hx.trans (le_max_left _ _)) ((norm_le_coeffL1 y).trans (hy.trans (le_max_right _ _)))
  have hP' : JetEq d (arrayPolynomial y) (q.comp a) := by
    apply (jetEq_iff _ _ _).mpr
    intro j hj
    rw [arrayPolynomial_coeff,dif_pos hj]
  let r := R (x,y)
  obtain ⟨hr,hre⟩ := formalQuotientRep_eval hk (normalizedJet x) (normalizedJet_const x)
    (arrayPolynomial y) q hP' hq
  have he : aeval (aeval t a) r=A := by
    have h := hre.eval t (rawLower_nilpotent t ht)
    rw [aeval_comp,aeval_comp,hAeq.symm] at h
    exact h
  refine ⟨r,hr,he,?_,hbound (x,y) hxy⟩
  intro j hj
  change (formalQuotientRep d k _).coeff j=0
  rw [formalQuotientRep_coeff,if_neg (by omega)]

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: DescendantWindow.lean -/

/-! The actual mass/window connection for arbitrary finite-p input and
continuous functional. The remaining issue is the choice of the early masked
witness by the sign weak-null argument and the sector support restriction.
This is not an unconditional existence theorem. Uncompiled source. -/
noncomputable section
open MeasureTheory Classical Filter Polynomial
open scoped BigOperators ENNReal Topology
namespace PositiveInvariantSubspace.LJW

variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN

/-- General stage-specific mass bound. Unlike a hypothesis on a late good
fraction, the inputs are all at the single earlier stage. The support
condition accounts exactly for the gcd test in the actual constructor. -/
theorem reachFraction_of_early_witness (p : Exponent) (hp : p.val≠⊤) (k j h : ℕ)
    (hk : 0< k) (hkj : k≤ j+1) (x : L p) (φ : L p→L[ℂ]ℂ) (hφ : ‖φ‖≤1)
    (a : RawVec g j) (z : RawVec g (j+1)) (c C α M : ℝ)
    (hc : 0< c) (hc1 : c≤1) (hC : 0< C) (hα : 0<α) (hM : 0< M)
    (ha : 3*c/4≤ rawL1 (cellWeight g j) a) (haU : rawL1 (cellWeight g j) a≤1+c/4)
    (hz : ∀ i,‖z i‖≤ C) (hz0 : ∀ i∉copyMask N hN j true,z i=0)
    (hzval : C*α≤‖φ (rawRealize g p (j+1) z)‖)
    (hcut : (1/M)^p.val.toReal⁻¹≤α/4)
    (he : ‖x-rawRealize g p j a‖^p.val.toReal≤(c/8)^p.val.toReal*(α/(4*M)))
    (hV : 2≤ nodeTestUpper j) (hW : M≤ nodeTestUpper j)
    (hlo : nodeTestLower j≤ c/4) (hhi : nodeTestLower j≤α/4)
    (hgrade : ∀ s : CopyWord h, ∃ r : ℕ,
      (∀ i, descendantVec g (j+1) h s (projectionCoords N hN p hp (j+1+h) x) i≠0→ Nat.ModEq (Nat.gcd N k) i.val r) ∧
      (∀ i, descendantVec g (j+1) h s (rawDualCoeffs N hN p (j+1+h) φ) i≠0→ Nat.ModEq (Nat.gcd N k) i.val r)) :
    α/(4*M)≤ reachFraction N hN k j h
      (projectionCoords N hN p hp (j+1+h) x) (rawDualCoeffs N hN p (j+1+h) φ) := by
  classical
  let v := fun s=> descendantVec g (j+1) h s (projectionCoords N hN p hp (j+1+h) x)
  let u := fun s=> descendantVec g (j+1) h s (rawDualCoeffs N hN p (j+1+h) φ)
  let G := fun s : CopyWord h=> rawL1 (cellWeight g (j+1)) (u s)≤ M ∧
    α/4≤ maskedL1 (cellWeight g (j+1)) (copyMask N hN j true) (u s)
  let H := fun s : CopyWord h=>‖rawRealize g p (j+1) (v s-rawInclusion g j a)‖≤ c/8
  have hG : α/(2*M)≤∑ s : CopyWord h, if G s then copyWeight h else 0 :=
    descendantDual_good N hN p hp (j+1) h φ hφ z (copyMask N hN j true) C α M hC hα hM hz hz0 hzval hcut
  have hH : (∑ s : CopyWord h, if H s then 0 else copyWeight h)≤α/(4*M) := by
    have hb := descendantInput_bad N hN p hp j h x a (c/8) (α/(4*M)) (by positivity) he
    dsimp only at hb
    simpa only [H,← not_le,ite_not] using! hb
  have hGH := intersect_good_mass (fun _ : CopyWord h=> copyWeight h) G H
    (α/(2*M)) (α/(4*M)) (fun _=>(copyWeight_pos h).le) hG hH
  have hmass : α/(4*M)≤∑ s : CopyWord h, if G s ∧ H s then copyWeight h else 0 := by
    convert hGH using 1 <;> field_simp [hM.ne'] <;> ring
  rw [reachFraction_sum]
  refine hmass.trans (Finset.sum_le_sum (fun s _=>?_))
  by_cases hs : G s ∧ H s
  · rw [if_pos hs]
    have hin := input_good_copy N hN p hp j a (v s) c hc hc1 ha haU hs.2
    have hleft := hin.2
    have hright := hs.1.2
    rw [copyMask_l1] at hleft hright
    simp only [Bool.false_eq_true,if_false,if_true] at hleft hright
    have ht : CopyPowerTest (K:=stageK j) N (stepLeft N hN j) (stepRight N hN j)
        (cellWeight g (j+1)) (nodeTestLower j) (nodeTestLower j) (nodeTestUpper j) (nodeTestUpper j) k (v s) (u s) := by
      exact ⟨hk,Nat.dvd_factorial hk hkj,hin.1.trans hV,hs.1.1.trans hW,hlo.trans hleft,hhi.trans hright,hgrade s⟩
    rw [if_pos ht]
  · rw [if_neg hs]
    split <;> simp [(copyWeight_pos h).le]

/-- In the coprime case the actual grade condition is automatic, so the
fixed early witness alone gives the full infinite window. -/
theorem coprime_window_of_early_witness (p : Exponent) (hp : p.val≠⊤) (k j : ℕ)
    (hk : 0< k) (hkj : k≤ j+1) (hcop : Nat.Coprime k N) (x : L p) (φ : L p→L[ℂ]ℂ) (hφ : ‖φ‖≤1)
    (a : RawVec g j) (z : RawVec g (j+1)) (c C α M : ℝ)
    (hc : 0< c) (hc1 : c≤1) (hC : 0< C) (hα : 0<α) (hM : 0< M)
    (ha : 3*c/4≤ rawL1 (cellWeight g j) a) (haU : rawL1 (cellWeight g j) a≤1+c/4)
    (hz : ∀ i,‖z i‖≤ C) (hz0 : ∀ i∉copyMask N hN j true,z i=0)
    (hzval : C*α≤‖φ (rawRealize g p (j+1) z)‖)
    (hcut : (1/M)^p.val.toReal⁻¹≤α/4)
    (he : ‖x-rawRealize g p j a‖^p.val.toReal≤(c/8)^p.val.toReal*(α/(4*M)))
    (hV : 2≤ nodeTestUpper j) (hW : M≤ nodeTestUpper j)
    (hlo : nodeTestLower j≤ c/4) (hhi : nodeTestLower j≤α/4)
    (hγ : 2*dyadic (j+1+4)≤(α/(4*M))/4) :
    FixedReachWindow ((powerLimit N hN p hp false)^k) (rawProjection g p hp)
      (fun n=> nodeGamma N hN (powerNodes N hN n)) x φ := by
  apply forwardWindow_of_fraction N hN p hp k j hk hkj x φ (α/(4*M)) (by positivity) hγ
  intro h
  apply reachFraction_of_early_witness N hN p hp k j h hk hkj x φ hφ a z c C α M
    hc hc1 hC hα hM ha haU hz hz0 hzval hcut he hV hW hlo hhi
  intro s
  have hg : Nat.gcd N k=1 := by exact hcop.symm.gcd_eq_one
  refine ⟨0,?_,?_⟩ <;> intro i _ <;> simp [hg,Nat.ModEq,Nat.mod_one]

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalUniformSplit.lean -/

/-! Whole-patch compactness for nonlinear ideal balls. Instead of separately
estimating every high power of the square selector, take a uniform compact
limit of the entire two-copy patch. The actual polynomial is recovered at
positive eta; its cost is bounded only AFTER fixing eta. Uncompiled. -/
noncomputable section
open Polynomial
open scoped BigOperators Matrix
namespace PositiveInvariantSubspace.LJW

section CornerContinuity
variable {Z ι κ : Type*} [TopologicalSpace Z] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

theorem JetMatrixContinuous.pad {A : Z→ Matrix ι ι ℂ} (hA : JetMatrixContinuous A)
    (e : ι↪κ) : JetMatrixContinuous (fun z=> paddedMatrix e (A z)) := by
  intro i j
  by_cases hi : i∈Set.range e
  · obtain ⟨a,rfl⟩ := hi
    by_cases hj : j∈Set.range e
    · obtain ⟨b,rfl⟩ := hj
      simpa only [paddedMatrix_apply] using hA a b
    · simpa only [paddedMatrix_col_zero e _ _ hj] using (continuous_const : Continuous (fun _ : Z=>(0:ℂ)))
  · simpa only [paddedMatrix_row_zero e _ _ hi] using (continuous_const : Continuous (fun _ : Z=>(0:ℂ)))

theorem JetMatrixContinuous.transport {A : Z→ Matrix ι ι ℂ} (hA : JetMatrixContinuous A)
    (e : ι≃κ) : JetMatrixContinuous (fun z=> transported e (A z)) := by
  intro i j
  exact hA (e.symm i) (e.symm j)

end CornerContinuity

/-- Evaluation of a polynomial divisible by X is divisible by the argument
in the generated commutative algebra, so it inherits its nilpotence. -/
theorem aeval_nilpotent_of_const_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) (D : ℕ) (hT : T^D=0) (a : JetPoly) (ha : a.coeff 0=0) :
    (aeval T a)^D=0 := by
  obtain ⟨p,hp⟩ := Polynomial.X_dvd_iff.mpr ha
  rw [hp,map_mul,aeval_X,(commute_matrix_aeval T T (Commute.refl T) p).mul_pow,hT,zero_mul]

/-- A shifted finite array recovers the quotient by X², even in the zero
ideal at dimension one or two. -/
theorem shiftedArray_factor (d : ℕ) (q : JetPoly) (hq : X^2∣q)
    (hcut : ∀ j : ℕ,d≤ j→ q.coeff j=0) :
    X^2*arrayPolynomial (fun j : Fin d=> q.coeff (j.val+2))=q := by
  ext j
  rcases j with _|j
  · simp [Polynomial.X_pow_dvd_iff.mp hq 0 (by omega)]
  rcases j with _|j
  · simp [pow_two,mul_assoc,coeff_X_mul,Polynomial.X_pow_dvd_iff.mp hq 1 (by omega)]
  · rw [pow_two,mul_assoc,coeff_X_mul,coeff_X_mul,arrayPolynomial_coeff]
    by_cases h : j< d
    · rw [dif_pos h]
    · rw [dif_neg h,hcut (j+1+1) (by omega)]

theorem shiftedArray_norm (d : ℕ) (q : JetPoly) (hcut : ∀ j : ℕ,d≤ j→ q.coeff j=0)
    (M : ℝ) (hM : 0≤ M) (h : coeffL1 (fun j : Fin d=> q.coeff j.val)≤ M) :
    ‖(fun j : Fin d=> q.coeff (j.val+2))‖≤ M := by
  apply (pi_norm_le_iff_of_nonneg hM).mpr
  intro j
  by_cases hj : j.val+2< d
  · exact (Finset.single_le_sum (s:=Finset.univ)
      (f:=fun i : Fin d=>‖q.coeff i.val‖) (fun i _=> norm_nonneg _) (Finset.mem_univ ⟨j.val+2,hj⟩)).trans h
  · rw [hcut _ (by omega),norm_zero]
    exact hM

section Actual
variable {D d m k : ℕ} (e : Fin d↪Fin D) (f : Fin (d*m)↪Fin D)

/-- The raw stable patch transported to the whole physical matrix. -/
def stableFullSquare (k : ℕ) (ζ : ℂ) (t : SquareMatrix d) (η : ℝ)
    (a c b : JetPoly) : SquareMatrix D :=
  paddedMatrix f (transported (companionOrder m d) (stableAveragePatch (m:=m) k ζ t η a c b))

theorem stableFullSquare_zero (hm : 2≤ m) (hd : d≤ m) (hk : 0< k) (hmk : k∣m-1)
    (hD : m*d≤ D) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k) (t : SquareMatrix d) (ht : t^d=0)
    (u : JetPoly) (hu : u.coeff 0=1) :
    let a := X^k*u
    let c := jetCoordinate k D u
    let b := jetLeftInverse c D
    stableFullSquare (D:=D) f k ζ t 0 a c b=
      paddedMatrix (plusCopy f (show 0< m by omega)) ((aeval t a)^2) := by
  dsimp only
  let a := X^k*u
  let c := jetCoordinate k D u
  let b := jetLeftInverse c D
  have ha0 : a.coeff 0=0 := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp [a,hi,pow_succ,mul_assoc]
  have hc := jetCoordinate_linear k D u
  have hb := jetLeftInverse_linear c D
  have ha := jetCoordinate_pow k D hk u hu
  have hcb := jetLeftInverse_right c hc.1 hc.2 D
  have he := stableAveragePatch_zero (m:=m) (show 0< m by omega) hk hmk
    (by have := Nat.mul_le_mul_right d (show 1≤ m by omega); omega : d≤ D) hζ t ht a c b
    ha0 hc.1 hc.2 hb.1 hb.2 hcb ha
  rw [stableFullSquare,he,transported_paddedMatrix,paddedMatrix_comp]
  rfl

theorem stableFullSquare_positive (hsep : ∀ i j,e i≠f j) (hm : 2≤ m) (hd : d≤ m)
    (hk : 0< k) (hmk : k∣m-1) (hD : m*d≤ D) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k)
    (t : SquareMatrix d) (ht : t^d=0) (u : JetPoly) (hu : u.coeff 0=1)
    (η : ℝ) (hη : 0<η) :
    let a := X^k*u
    let c := jetCoordinate k D u
    let b := jetLeftInverse c D
    let q := X*nonlinearTraceRep D k a b (rawSelector m d η)
    X^2∣q ∧ stableFullSquare f k ζ t η a c b=aeval (aeval (companionBase e f t η) a) q := by
  dsimp only
  let a := X^k*u
  let c := jetCoordinate k D u
  let b := jetLeftInverse c D
  let q := X*nonlinearTraceRep D k a b (rawSelector m d η)
  have ha0 : a.coeff 0=0 := by
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp [a,hi,pow_succ,mul_assoc]
  have hc := jetCoordinate_linear k D u
  have hb := jetLeftInverse_linear c D
  have ha := jetCoordinate_pow k D hk u hu
  have hraw0 : (rawSelector m d η).coeff 0=0 := by
    apply rawSelector_coeff_zero
    intro j _; omega
  have hq := (nonlinearTrace_patch_support D k a b (rawSelector m d η) ha0 hb.1 hraw0).1
  have hq0 := Polynomial.X_pow_dvd_iff.mp hq 0 (by omega)
  have hqa0 : (q.comp a).coeff 0=0 := by rw [comp_coeff_zero _ _ ha0,hq0]
  have hleft := nonlinearTrace_old_zero hm hd hk
    (by have := Nat.mul_le_mul_right d (show 1≤ m by omega); omega : d≤ D) hζ t ht η a c b
    ha0 hc.1 hc.2 hb.1 hb.2 ha
  have hright := stableAveragePatch_positive hm hd hk hmk hD hζ t ht η hη a c b hc.1 hc.2 hb.1 hb.2 ha
  refine ⟨hq,?_⟩
  rw [stableFullSquare,hright,transported_aeval,transported_aeval]
  change paddedMatrix f (aeval (aeval (orderedCompanion m t η) a) q) = aeval (aeval (companionBase e f t η) a) q
  conv_rhs => rw [←aeval_comp,companionBase,paddedPair_eval e f hsep _ _ _ hqa0,aeval_comp,aeval_comp]
  erw [hleft,paddedMatrix_zero,zero_add]

/-- Formula used at zero coupling. Multiplication by the squared corner is
what permits a nonzero constant term of the remaining quotient polynomial. -/
theorem stable_fullPatch_zero (hsep : ∀ i j,e i≠f j) (hm : 0< m)
    (A : SquareMatrix d) (P Q : JetPoly) :
    let U := paddedMatrix e A+paddedMatrix (plusCopy f hm) A
    U^2*aeval U P+paddedMatrix (plusCopy f hm) (A^2)*aeval U (Q-P)=
      paddedMatrix e (A^2*aeval A P)+paddedMatrix (plusCopy f hm) (A^2*aeval A Q) := by
  dsimp only
  let r := plusCopy f hm
  let U := paddedMatrix e A+paddedMatrix r A
  have hsep' := plusCopy_separate e f hsep hm
  have hL : CornerRight e U A := by
    intro B
    rw [mul_add,←paddedMatrix_mul,paddedMatrix_disjoint_mul e r hsep',add_zero]
  have hR : CornerRight r U A := by
    intro B
    rw [mul_add,paddedMatrix_disjoint_mul r e (fun i j=>(hsep' j i).symm),←paddedMatrix_mul,zero_add]
  have h2 : U^2=paddedMatrix e (A^2)+paddedMatrix r (A^2) := paddedPair_pow_succ e r hsep' A A 1
  rw [h2,add_mul,hL.aeval P (A^2),hR.aeval P (A^2),hR.aeval (Q-P) (A^2)]
  rw [add_assoc,←paddedMatrix_add,map_sub,mul_sub]
  unfold r
  congr 2
  abel

set_option maxHeartbeats 1400000 in
/-- All nonlinear coefficients are allowed to vary in the compact ball.
For each fixed k, choose eta uniformly, then a uniform allowed perturbation
of the underlying matrix. The output lies in the actual nonlinear ball. -/
theorem uniform_formal_split (hsep : ∀ i j,e i≠f j) (hm : 2≤ m) (hd : 0< d) (hdm : d≤ m)
    (hD : m*d≤ D) (k : ℕ) (hk : 0< k) (hmk : k∣m-1) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ k)
    (t : SquareMatrix d) (ht : LowerWidth t 1)
    (hs : ∀ i j : Fin d,i.val=j.val+1→ t i j≠0)
    (w : Fin D→ℝ) (ω C γ : ℝ) (hω : 0<ω) (hw : ∀ i,ω≤ w i) (hγ : 0<γ) :
    ∃ η₀ : ℝ,0<η₀ ∧ ∀ η : ℝ,0<η→η≤η₀→ EndpointBound w (companionBase e f t η) 1→
      ∃ ε : ℝ,0<ε ∧ ∀ S : SquareMatrix D,S^D=0→ EndpointBound w S 1→
        EndpointBound w (S-companionBase e f t η) ε→
        ∀ x : Fin D→ℂ,‖x‖≤ C→∀ A B : SquareMatrix d,
          RawFormalBall (fun i=> w (e i)) t (X^k*normalizedJet x) A→
          RawFormalBall (fun i=> w (plusCopy f (show 0< m by omega) i)) t (X^k*normalizedJet x) B→
          ∃ R : SquareMatrix D,RawFormalBall w S (X^k*normalizedJet x) R ∧
            EndpointBound w (R-(paddedMatrix e A+paddedMatrix (plusCopy f (show 0< m by omega)) B)) γ := by
  let hm0 : 0< m := by omega
  let r := plusCopy f hm0
  let Z := (Fin D→ℂ)×((Fin d→ℂ)×(Fin d→ℂ))
  let a : Z→ JetPoly := fun z=> X^k*normalizedJet z.1
  let c : Z→ JetPoly := fun z=> jetCoordinate k D (normalizedJet z.1)
  let b : Z→ JetPoly := fun z=> jetLeftInverse (c z) D
  let P : Z→ JetPoly := fun z=> arrayPolynomial z.2.1
  let Q : Z→ JetPoly := fun z=> arrayPolynomial z.2.2
  let U : ℝ×Z→ SquareMatrix D := fun z=> aeval (companionBase e f t z.1) (a z.2)
  let Y : ℝ×Z→ SquareMatrix D := fun z=> stableFullSquare f k ζ t z.1 (a z.2) (c z.2) (b z.2)
  let F : ℝ×Z→ SquareMatrix D := fun z=> (U z)^2*aeval (U z) (P z.2)+Y z*aeval (U z) (Q z.2-P z.2)
  have hnil := rawLower_nilpotent t ht
  have hVnil (η : ℝ) : (companionBase e f t η)^D=0 := by
    have hB : (orderedCompanion m t η)^D=0 := by
      rw [orderedCompanion,←transported_pow,pow_eq_zero_of_le hD (rawCompanion_nilpotent hm t hnil η)]
      ext i j
      obtain ⟨x,rfl⟩ := (companionOrder m d).surjective i
      obtain ⟨y,rfl⟩ := (companionOrder m d).surjective j
      rw [transported_apply]; rfl
    have hdD : d≤ D := by have := Nat.mul_le_mul_right d (show 1≤ m by omega); omega
    have htD := pow_eq_zero_of_le hdD hnil
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (show D≠0 by omega)
    have hpair : (companionBase e f t η)^D=
        paddedMatrix e (t^D)+paddedMatrix f ((orderedCompanion m t η)^D) := by
      unfold companionBase
      calc
        _ = (paddedMatrix e t+paddedMatrix f (orderedCompanion m t η))^(l+1) := congrArg (fun j : ℕ=>(paddedMatrix e t+paddedMatrix f (orderedCompanion m t η))^j) hl
        _ = paddedMatrix e (t^(l+1))+paddedMatrix f ((orderedCompanion m t η)^(l+1)) :=
          paddedPair_pow_succ e f hsep _ _ l
        _ = _ := congrArg (fun j : ℕ=> paddedMatrix e (t^j)+paddedMatrix f ((orderedCompanion m t η)^j)) hl.symm
    rw [hpair,htD,hB,paddedMatrix_zero,paddedMatrix_zero,add_zero]
  have ha0 (z : Z) : (a z).coeff 0=0 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp [a,hj,pow_succ,mul_assoc]
  have hUnil (z : ℝ×Z) : (U z)^D=0 := aeval_nilpotent_of_const_zero _ _ (hVnil z.1) _ (ha0 z.2)
  have hXc : JetCoeffContinuous (fun z : ℝ×Z=> normalizedJet z.2.1) := normalizedJet_continuous
    (fun i=>(continuous_apply i).comp (continuous_fst.comp continuous_snd))
  have hac : JetCoeffContinuous (fun z : ℝ×Z=> a z.2) := (jetContinuous_const _).mul hXc
  have hcc : JetCoeffContinuous (fun z : ℝ×Z=> c z.2) := jetCoordinate_continuous k D hXc
  have hbc : JetCoeffContinuous (fun z : ℝ×Z=> b z.2) := jetLeftInverse_continuous hcc
    (fun z=>(jetCoordinate_linear k D (normalizedJet z.2.1)).1) D
  have hPc : JetCoeffContinuous (fun z : ℝ×Z=> P z.2) := jetArrayPolynomial_continuous _
    (fun i=>(continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have hQc : JetCoeffContinuous (fun z : ℝ×Z=> Q z.2) := jetArrayPolynomial_continuous _
    (fun i=>(continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hVc : JetMatrixContinuous (fun z : ℝ×Z=> companionBase e f t z.1) :=
    (jetMatrix_const (paddedMatrix e t)).add (((rawCompanion_continuous t continuous_fst).transport (companionOrder m d)).pad f)
  have hUc : JetMatrixContinuous U := hVc.aeval D (fun z=> hVnil z.1) hac
  have hYc : JetMatrixContinuous Y := ((stableAveragePatch_continuous hm k ζ t hnil continuous_fst hac hcc hbc
    (fun z=>(jetCoordinate_linear k D (normalizedJet z.2.1)).1)).transport (companionOrder m d)).pad f
  have hFc : JetMatrixContinuous F := ((hUc.pow 2).mul (hUc.aeval D hUnil hPc)).add
    (hYc.mul (hUc.aeval D hUnil (hQc.sub hPc)))
  obtain ⟨L,hL,hrep⟩ := rawFormalRep_uniform (D:=D) hd hk t ht hs C
  let C₀ := max C L
  obtain ⟨η₀,hη₀,hsmall⟩ := uniform_entry_patch F hFc w ω C₀ (γ/4) hω hw (by positivity)
  refine ⟨η₀,hη₀,?_⟩
  intro η hη hηle hV
  let q₀ : Z→ JetPoly := fun z=> X*nonlinearTraceRep D k (a z) (b z) (rawSelector m d η)
  let q : Z→ JetPoly := fun z=> X^2*P z+q₀ z*(Q z-P z)
  let poly : Z→ JetPoly := fun z=>(q z).comp (a z)
  have haC : JetCoeffContinuous a := (jetContinuous_const _).mul (normalizedJet_continuous
    (fun i=>(continuous_apply i).comp continuous_fst))
  have hbC : JetCoeffContinuous b := jetLeftInverse_continuous
    (jetCoordinate_continuous k D (normalizedJet_continuous (fun i=>(continuous_apply i).comp continuous_fst)))
    (fun z=>(jetCoordinate_linear k D (normalizedJet z.1)).1) D
  have htrace : JetCoeffContinuous (fun z=>((a z).comp (rawSelector m d η)).comp (b z)) := by
    have hh0 : (rawSelector m d η).coeff 0=0 := by
      apply rawSelector_coeff_zero
      intro j _; omega
    exact (haC.comp (jetContinuous_const _) (fun _=> hh0)).comp hbC (fun z=>(jetLeftInverse_linear (c z) D).1)
  have hdec : JetCoeffContinuous (fun z=> nonlinearTraceRep D k (a z) (b z) (rawSelector m d η)) := by
    intro j
    by_cases hj : j< D
    · simpa only [nonlinearTraceRep,jetDecimate_coeff,if_pos hj] using htrace (k*j)
    · simpa only [nonlinearTraceRep,jetDecimate_coeff,if_neg hj] using (continuous_const : Continuous (fun _ : Z=>(0:ℂ)))
  have hqC : JetCoeffContinuous q := ((jetContinuous_const _).mul (jetArrayPolynomial_continuous _
    (fun i=>(continuous_apply i).comp (continuous_fst.comp continuous_snd)))).add
      (((jetContinuous_const _).mul hdec).mul
        ((jetArrayPolynomial_continuous _ (fun i=>(continuous_apply i).comp (continuous_snd.comp continuous_snd))).sub
          (jetArrayPolynomial_continuous _ (fun i=>(continuous_apply i).comp (continuous_fst.comp continuous_snd)))))
  obtain ⟨cost,hcost,hcostB⟩ := uniform_truncated_polyCost C₀ poly (hqC.comp haC ha0) D
  let ε := γ/(4*cost)
  have hε : 0<ε := div_pos hγ (by positivity)
  refine ⟨ε,hε,?_⟩
  intro S hSNil hS hclose x hx A B hA hB
  obtain ⟨pA,hpA,hAe,hAc,hAm⟩ := hrep _ x hx A hA
  obtain ⟨pB,hpB,hBe,hBc,hBm⟩ := hrep _ x hx B hB
  let z : Z := (x,(fun j=> pA.coeff (j.val+2)),(fun j=> pB.coeff (j.val+2)))
  have hz : ‖z‖≤ C₀ := by
    simp only [z,Prod.norm_def]
    exact max_le (hx.trans (le_max_left _ _)) (max_le
      ((shiftedArray_norm d pA hAc L hL.le hAm).trans (le_max_right _ _))
      ((shiftedArray_norm d pB hBc L hL.le hBm).trans (le_max_right _ _)))
  have hp : X^2*P z=pA := shiftedArray_factor d pA hpA hAc
  have hqB : X^2*Q z=pB := shiftedArray_factor d pB hpB hBc
  have hzero : F (0,z)=paddedMatrix e A+paddedMatrix r B := by
    have hU0 : U (0,z)=paddedMatrix e (aeval t (a z))+paddedMatrix r (aeval t (a z)) := by
      dsimp only [U]
      erw [companionBase_zero e f hm0,twoCopyBase,paddedPair_eval e r (plusCopy_separate e f hsep hm0) _ _ _ (ha0 z)]
    have hY0 : Y (0,z)=paddedMatrix r ((aeval t (a z))^2) :=
      stableFullSquare_zero f hm hdm hk hmk hD hζ t hnil (normalizedJet x) (normalizedJet_const x)
    have hpa : (aeval t (a z))^2*aeval (aeval t (a z)) (P z)=A := by
      calc
        _ = aeval (aeval t (a z)) (X^2*P z) := by simp
        _ = A := by rw [hp]; exact hAe
    have hpb : (aeval t (a z))^2*aeval (aeval t (a z)) (Q z)=B := by
      calc
        _ = aeval (aeval t (a z)) (X^2*Q z) := by simp
        _ = B := by rw [hqB]; exact hBe
    unfold F
    rw [hU0,hY0,stable_fullPatch_zero e f hsep hm0,hpa,hpb]
  obtain ⟨hq0,hYη⟩ := stableFullSquare_positive e f hsep hm hdm hk hmk hD hζ t hnil
    (normalizedJet x) (normalizedJet_const x) η hη
  have hqDvd : X^2∣q z := by
    obtain ⟨v,hv⟩ := hq0
    refine ⟨P z+v*(Q z-P z),?_⟩
    change X^2*P z+q₀ z*(Q z-P z)=_
    rw [show q₀ z=X^2*v from hv]
    ring
  have hFη : F (η,z)=aeval (aeval (companionBase e f t η) (a z)) (q z) := by
    unfold F q
    rw [map_add,map_mul _ (X^2 : JetPoly) (P z),map_pow _ (X : JetPoly),aeval_X,map_mul _ (q₀ z) (Q z-P z)]
    change (U (η,z))^2*aeval (U (η,z)) (P z)+Y (η,z)*aeval (U (η,z)) (Q z-P z)=_
    rw [show Y (η,z)=aeval (U (η,z)) (q₀ z) from hYη]
  have hbase := hsmall z hz η hη.le hηle
  rw [hzero,hFη] at hbase
  have hw0 : ∀ i,0≤ w i := fun i=> hω.le.trans (hw i)
  have hpert := endpoint_aeval_sub w hw0 S (companionBase e f t η) hS hV ε hclose (rawPowerRep D (poly z))
  rw [rawPowerRep_eval S hSNil,rawPowerRep_eval _ (hVnil η)] at hpert
  change EndpointBound w (aeval S ((q z).comp (a z))-aeval (companionBase e f t η) ((q z).comp (a z))) _ at hpert
  rw [aeval_comp,aeval_comp] at hpert
  have he : cost*ε=γ/4 := by dsimp [ε]; field_simp [hcost.ne']
  have hpert' := endpoint_mono (N:=γ/4) hw0 hpert (by
    rw [←he]; exact mul_le_mul_of_nonneg_right (hcostB z hz) hε.le)
  let G := aeval (aeval S (a z)) (q z)
  let target := paddedMatrix e A+paddedMatrix r B
  have herr := endpoint_triangle w hw0 G (aeval (aeval (companionBase e f t η) (a z)) (q z)) target
    (γ/4) (γ/4) hpert' hbase
  have htarget : EndpointBound w target 1 := paddedPair_endpoint e r
    (plusCopy_separate e f hsep hm0) w hw0 A B 1 hA.1 hB.1
  let E := γ/4+γ/4
  let scalar : ℂ := (((1+E)⁻¹:ℝ):ℂ)
  obtain ⟨hb,he'⟩ := endpoint_normalize_patch w hw0 G target E (by dsimp [E]; positivity) htarget herr
  let final := Polynomial.C scalar*q z
  have hf : aeval (aeval S (a z)) final=scalar • G := by
    simp [final,G,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul]
  refine ⟨scalar • G,⟨hb,final,?_,hf.symm⟩,?_⟩
  · obtain ⟨v,hv⟩ := hqDvd
    exact ⟨Polynomial.C scalar*v,by dsimp [final]; rw [hv]; ring⟩
  · exact endpoint_mono hw0 he' (by dsimp [E]; linarith)

end Actual
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: PowerTowerGoodMass.lean -/

/-! Select the actual early witness and connect the descendant estimates to
ordinary cyclicity. The first-hit argument works for either half, including
p=1. No representation of the full Lp dual and no Rademacher convergence
lemma is required. Uncompiled source. -/
noncomputable section
open MeasureTheory Classical Filter Polynomial
open scoped BigOperators ENNReal Topology
namespace PositiveInvariantSubspace.LJW

/-- A genuine cutoff for the dual tail, for every finite real exponent. -/
theorem firstHit_dual_cutoff (p : Exponent) (hp : p.val≠⊤) (α : ℝ) (hα : 0<α) :
    ∃ M : ℝ,1≤ M ∧ (1/M)^p.val.toReal⁻¹≤α/4 := by
  let r := p.val.toReal
  have hr : 0< r := lt_of_lt_of_le zero_lt_one (finiteExponent_ge_one p hp)
  let t := (α/4)^r
  have ht : 0< t := Real.rpow_pos_of_pos (by linarith) _
  let M := 1+1/t
  have hM : 1≤ M := by
    unfold M
    linarith [div_nonneg zero_le_one ht.le]
  have hm0 : 0< M := by linarith
  have hle : 1/M≤ t := by
    apply (div_le_iff₀ hm0).mpr
    have he : t*M=t+1 := by unfold M; field_simp [ht.ne'] <;> ring
    linarith
  refine ⟨M,hM,?_⟩
  calc
    _ ≤ t^r⁻¹ := Real.rpow_le_rpow (by positivity) hle (inv_nonneg.mpr hr.le)
    _ = α/4 := by unfold t; rw [←Real.rpow_mul (by linarith : 0≤α/4),mul_inv_cancel₀ hr.ne',Real.rpow_one]

variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN

theorem halfCells_copyMask (j : ℕ) (b : Bool) : halfCells g j b=copyMask N hN j b := by
  unfold halfCells copyMask
  congr 1
  ext i
  cases b <;> rfl

/-- Pick a fixed earlier stage after ALL needed tolerances and masses have
been chosen. The later stage is no longer allowed to move the margin.
Only actual common grade support is required for N>1. -/
theorem firstHit_forward_window (p : Exponent) (hp : p.val≠⊤) (k : ℕ) (hk : 0< k)
    (x : L p) (φ : L p→L[ℂ]ℂ) (hx : ‖x‖=1) (hφ : ‖φ‖=1)
    (hgrade : ∀ j h (s : CopyWord h), ∃ r : ℕ,
      (∀ i,descendantVec g (j+1) h s (projectionCoords N hN p hp (j+1+h) x) i≠0→ Nat.ModEq (Nat.gcd N k) i.val r) ∧
      (∀ i,descendantVec g (j+1) h s (rawDualCoeffs N hN p (j+1+h) φ) i≠0→ Nat.ModEq (Nat.gcd N k) i.val r)) :
    FixedReachWindow ((powerLimit N hN p hp false)^k) (rawProjection g p hp)
      (fun n=> nodeGamma N hN (powerNodes N hN n)) x φ := by
  classical
  obtain ⟨C,α,hC,hα,hprobe⟩ := uniform_late_half_probe g p hp φ hφ true
  obtain ⟨M,hM,hcut⟩ := firstHit_dual_cutoff p hp α hα
  have hM0 : 0< M := by linarith
  let ρ : ℝ := α/(4*M)
  have hρ : 0<ρ := by unfold ρ; positivity
  let c := ‖intoOne p x‖
  have hc : 0< c := by
    apply norm_pos_iff.mpr
    intro hz
    have hzero : x=0 := intoOne_injective p (by rw [hz,map_zero])
    rw [hzero,norm_zero] at hx
    norm_num at hx
  have hc1 : c≤1 := (intoOneLinear_bound p x).trans hx.le
  let r := p.val.toReal
  have hr : 0< r := lt_of_lt_of_le zero_lt_one (finiteExponent_ge_one p hp)
  let ε : ℝ := min (c/4) ((c/8)*ρ^r⁻¹)
  have hε : 0<ε := lt_min (by linarith) (by positivity)
  have hproj : ∀ᶠ n in atTop, ‖x-rawProjection g p hp n x‖<ε := by
    have ht := ((tendsto_const_nhds (x:=x)).sub (rawProjection_tendsto g p hp x)).norm
    rw [sub_self,norm_zero] at ht
    exact ht.eventually (gt_mem_nhds hε)
  obtain ⟨n1,hn1⟩ := eventually_atTop.1 hproj
  have hdy : Tendsto (fun n:ℕ=>2*dyadic (n+1+4)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n:ℕ=> dyadic (n+1+4)) atTop (𝓝 0) := by
      unfold dyadic
      simpa [Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num)).comp (tendsto_add_atTop_nat 5)
    simpa only [mul_zero] using (tendsto_const_nhds (x:=(2:ℝ))).mul ht
  obtain ⟨n2,hn2⟩ := eventually_atTop.1 (hdy.eventually (gt_mem_nhds (by linarith : 0<ρ/4)))
  obtain ⟨n3,hn3⟩ := exists_nat_ge (max M (max (4/c) (4/α)))
  let n0 := max k (max n1 (max n2 n3))
  obtain ⟨j,hj,z,hz,hz0,hzval⟩ := hprobe n0
  have hj1 : n1≤ j := by unfold n0 at hj; omega
  have hj2 : n2≤ j := by unfold n0 at hj; omega
  have hj3 : n3≤ j := by unfold n0 at hj; omega
  have hkj : k≤ j+1 := by unfold n0 at hj; omega
  have hjr : (n3:ℝ)≤ j := by exact_mod_cast hj3
  have hMbound : M≤ nodeTestUpper j := by
    have h := (le_max_left M (max (4/c) (4/α))).trans (hn3.trans hjr)
    unfold nodeTestUpper
    linarith
  have hVbound : (2:ℝ)≤ nodeTestUpper j := by unfold nodeTestUpper; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hjpos : 0<(j:ℝ)+4 := by positivity
  have hclow : nodeTestLower j≤ c/4 := by
    have h := (le_max_left (4/c) (4/α)).trans ((le_max_right M _).trans (hn3.trans hjr))
    unfold nodeTestLower
    apply (div_le_iff₀ hjpos).mpr
    have hmul := (div_le_iff₀ hc).mp h
    nlinarith
  have halow : nodeTestLower j≤α/4 := by
    have h := (le_max_right (4/c) (4/α)).trans ((le_max_right M _).trans (hn3.trans hjr))
    unfold nodeTestLower
    apply (div_le_iff₀ hjpos).mpr
    have hmul := (div_le_iff₀ hα).mp h
    nlinarith
  let a := projectionCoords N hN p hp j x
  have ha : rawRealize g p j a=rawProjection g p hp j x := (projectionCoords_spec N hN p hp j x).symm
  have herr : ‖x-rawRealize g p j a‖≤ε := by rw [ha]; exact (hn1 j hj1).le
  have hanorm : ‖rawRealize g p j a‖≤1 := by
    rw [ha]
    exact ((rawProjection g p hp j).le_opNorm x).trans (by rw [hx,mul_one]; exact (rawProjection_spec g p hp j).2)
  have haU : rawL1 (cellWeight g j) a≤1+c/4 := by
    have h := (rawL1_le_realize_norm g p hp j a).trans hanorm
    linarith
  have hal1 : 3*c/4≤ rawL1 (cellWeight g j) a := by
    rw [rawL1_eq_oneNorm,←intoOne_realize g p j a]
    have h := norm_add_le (intoOne p x-intoOne p (rawRealize g p j a)) (intoOne p (rawRealize g p j a))
    rw [sub_add_cancel,←map_sub] at h
    have hb := intoOneLinear_bound p (x-rawRealize g p j a)
    have he := herr.trans (min_le_left _ _)
    change c≤_ at h
    change ‖intoOne p (x-rawRealize g p j a)‖ ≤ _ at hb
    linarith only [h, hb, he]
  have herrpow : ‖x-rawRealize g p j a‖^r≤(c/8)^r*ρ := by
    calc
      _ ≤ ((c/8)*ρ^r⁻¹)^r := Real.rpow_le_rpow (norm_nonneg _) (herr.trans (min_le_right _ _)) hr.le
      _ = _ := by rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ.le _),←Real.rpow_mul hρ.le,inv_mul_cancel₀ hr.ne',Real.rpow_one]
  apply forwardWindow_of_fraction N hN p hp k j hk hkj x φ ρ hρ (hn2 j hj2).le
  intro h
  exact reachFraction_of_early_witness N hN p hp k j h hk hkj x φ hφ.le a z c C α M
    hc hc1 hC hα hM0 hal1 haU hz (by rw [←halfCells_copyMask N hN j true]; exact hz0)
    (by simpa [mul_comm C α] using hzval) hcut herrpow hVbound hMbound hclow halow (hgrade j h)

/-- All forward coprime powers on every actual finite-p Lebesgue space.
No grade support assumptions are left for this theorem. It concerns the
concrete powerLimit constructed in work20, not a new abstract tower.
The source has not yet been compiled. -/
theorem powerLimit_forward_coprime_transitive (p : Exponent) (hp : p.val≠⊤) (k : ℕ)
    (hk : 0< k) (hcop : Nat.Coprime k N) : TransitiveAt p ((powerLimit N hN p hp false)^k) := by
  apply transitiveAt_of_fixed_reach_windows p _ (rawProjection g p hp) (fun n=> nodeGamma N hN (powerNodes N hN n))
  · intro n
    exact (rawProjection_spec g p hp n).2
  · intro x
    simpa only [sub_self,norm_zero] using ((tendsto_const_nhds (x:=x)).sub (rawProjection_tendsto g p hp x)).norm
  · exact powerGamma_tendsto N hN
  · intro x φ hx hφ
    apply firstHit_forward_window N hN p hp k hk x φ hx hφ
    intro j h s
    have hg : Nat.gcd N k=1 := by exact hcop.symm.gcd_eq_one
    refine ⟨0,?_,?_⟩ <;> intro i _ <;> simp [hg,Nat.ModEq,Nat.mod_one]

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalReachRestore.lean -/

/-! Restore the positive first subdiagonal uniformly for the entire bounded
nonlinear jet family. No power bound on the nonlinear operator is assumed:
we obtain finite coefficient bounds and normalize the actual witness.
Uncompiled source. -/
noncomputable section
open Polynomial
open scoped BigOperators Matrix ComplexOrder
namespace PositiveInvariantSubspace.LJW

/-- A finite family of existential upper bounds has a single upper bound. -/
theorem finite_common_upper {ι : Type*} (s : Finset ι) (P : ι→ℝ→ Prop)
    (h : ∀ i∈s,∃ b : ℝ,0< b ∧ ∀ c,b≤ c→ P i c) :
    ∃ b : ℝ,0< b ∧ ∀ c,b≤ c→∀ i∈s,P i c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨b,hb,hbP⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨a,ha,haP⟩ := ih (fun j hj=> h j (Finset.mem_insert_of_mem hj))
    refine ⟨max a b,ha.trans_le (le_max_left _ _),?_⟩
    intro c hc j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hbP c ((le_max_right _ _).trans hc)
    · exact haP c ((le_max_left _ _).trans hc) j hj

/-- A finite family of uniform positive radii can be made simultaneous. -/
theorem finite_common_radius {ι : Type*} (s : Finset ι) (P : ι→ℝ→ Prop)
    (h : ∀ i∈s,∃ b : ℝ,0< b ∧ ∀ c,0< c→ c≤ b→ P i c) :
    ∃ b : ℝ,0< b ∧ ∀ c,0< c→ c≤ b→∀ i∈s,P i c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨b,hb,hbP⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨a,ha,haP⟩ := ih (fun j hj=> h j (Finset.mem_insert_of_mem hj))
    refine ⟨min a b,lt_min ha hb,?_⟩
    intro c hc hcb j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact hbP c hc (hcb.trans (min_le_right _ _))
    · exact haP c hc (hcb.trans (min_le_left _ _)) j hj

theorem normalizedJet_bound {D : ℕ} (x : Fin D→ℂ) (C : ℝ) (hx : ‖x‖≤ C)
    (j : ℕ) : ‖(normalizedJet x).coeff j‖≤ max 1 C := by
  cases j with
  | zero => simpa only [normalizedJet_const,norm_one] using (le_max_left (1:ℝ) C)
  | succ j =>
    rw [normalizedJet_coeff]
    split
    · exact (norm_le_pi_norm x _).trans (hx.trans (le_max_right _ _))
    · simp only [norm_zero]; exact zero_le_one.trans (le_max_left _ _)

/-- The coefficient mass and the perturbation cost of every allowed power
are bounded on the same parameter ball. This includes all exponents in the
retained window; the bounds do not depend on which observation succeeds. -/
theorem uniform_formal_power_bounds (D K : ℕ) (C : ℝ) :
    ∃ L : ℝ,0< L ∧ ∀ k≤ K,∀ l< D,∀ x : Fin D→ℂ,‖x‖≤ C→
      let a := (X^k*normalizedJet x)^l
      coeffL1 (fun j : Fin D=> a.coeff j.val)≤ L ∧
      rawPolyCost (rawPowerRep D a)≤ L := by
  let s := (Finset.range (K+1)).product (Finset.range D)
  let P := fun i : ℕ×ℕ=> fun M : ℝ=>∀ x : Fin D→ℂ,‖x‖≤ C→
    let a := (X^i.1*normalizedJet x)^i.2
    coeffL1 (fun j : Fin D=> a.coeff j.val)≤ M ∧ rawPolyCost (rawPowerRep D a)≤ M
  have h : ∀ i∈s,∃ M : ℝ,0< M ∧ ∀ c,M≤ c→ P i c := by
    intro i hi
    let f : (Fin D→ℂ)→ JetPoly := fun x=>(X^i.1*normalizedJet x)^i.2
    have hf : JetCoeffContinuous f := ((jetContinuous_const _).mul
      (normalizedJet_continuous (fun j=> continuous_apply j))).pow i.2
    obtain ⟨b,hb,hB⟩ := uniform_truncated_coeffMass C f hf D
    refine ⟨b+(D:ℝ)*b,by positivity,?_⟩
    intro c hc x hx
    refine ⟨(hB x hx).trans (by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) D) hb.le]),?_⟩
    exact (rawPowerRep_cost_le D (f x)).trans
      ((mul_le_mul_of_nonneg_left (hB x hx) (by positivity)).trans (by linarith))
  obtain ⟨L,hL,hP⟩ := finite_common_upper s P h
  refine ⟨L,hL,?_⟩
  intro k hk l hl x hx
  exact hP L le_rfl (k,l) (by simp [s,show k< K+1 by omega,hl]) x hx

theorem endpoint_eval_truncated {D : ℕ} (w : Fin D→ℝ) (hw : ∀ i,0≤ w i)
    (S : SquareMatrix D) (hS : EndpointBound w S 1) (hNil : S^D=0) (p : JetPoly) :
    EndpointBound w (aeval S p) (coeffL1 (fun j : Fin D=> p.coeff j.val)) := by
  rw [←arrayEval_trunc S hNil p]
  unfold arrayEval coeffL1
  rw [Fin.sum_univ_eq_sum_range (fun j => p.coeff j • S^j),Fin.sum_univ_eq_sum_range (fun j => ‖p.coeff j‖)]
  exact endpoint_poly_sum w hw S hS p.coeff D

/-- Perturbing the underlying matrix, not the generally noncontractive
nonlinear evaluation, controls the retained observation. -/
theorem rawPair_jet_power_difference {D : ℕ} (w : Fin D→ℝ) (ω ε L : ℝ)
    (hω : 0<ω) (hw : ∀ i,ω≤ w i) (A B : SquareMatrix D)
    (hA : EndpointBound w A 1) (hB : EndpointBound w B 1)
    (ha : A^D=0) (hb : B^D=0) (he : EndpointBound w (A-B) ε)
    (p : JetPoly) (l : ℕ) (hc : rawPolyCost (rawPowerRep D (p^l))≤ L)
    (v u : Fin D→ℂ) (V W : ℝ) (hv : rawL1 w v≤ V) (hu : rawL1 w u≤ W) :
    ‖rawPair w ((aeval A p)^l *ᵥ v) u-rawPair w ((aeval B p)^l *ᵥ v) u‖≤ L*ε*V*W/ω := by
  have hw0 : ∀ i,0≤ w i := fun i=>(hω.le.trans (hw i))
  have h := endpoint_aeval_sub w hw0 A B hA hB ε he (rawPowerRep D (p^l))
  rw [rawPowerRep_eval A ha,rawPowerRep_eval B hb,map_pow,map_pow] at h
  have h' := endpoint_mono hw0 h (mul_le_mul_of_nonneg_right hc he.1)
  rw [←rawPair_matrix_sub]
  refine (endpoint_pair_bound w ω hω hw _ _ h' v u).trans ?_
  have hv0 : 0≤ rawL1 w v := Finset.sum_nonneg (fun i _=> mul_nonneg (hw0 i) (norm_nonneg _))
  have hu0 : 0≤ rawL1 w u := Finset.sum_nonneg (fun i _=> mul_nonneg (hw0 i) (norm_nonneg _))
  exact div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hv h'.1)
    hu hu0 (mul_nonneg h'.1 (hv0.trans hv))) hω.le

/-- Restore admissibility and obtain a phase-normalized witness in the
ACTUAL nonlinear ideal ball. The scalar also absorbs its coefficient mass. -/
theorem restore_uniform_formal_reach {D K : ℕ} (A : SquareMatrix D)
    (w : Fin D→ℝ) (ω M δ μ V W C : ℝ) (hω : 0<ω) (hw : ∀ i,ω≤ w i)
    (hM : M<1) (hδ : 0<δ) (hμ : 0<μ) (hV : 0≤ V) (hW : 0≤ W)
    (hA : EndpointBound w A M) (hp : ∀ i j,0≤ A i j) (hl : LowerWidth A 1)
    (Test : ℕ→(Fin D→ℂ)→(Fin D→ℂ)→ Prop)
    (hReach : ∀ (k : ℕ) (x : Fin D → ℂ) (v u : Fin D → ℂ),‖x‖≤ C→ Test k v u→ k≤ K ∧ rawL1 w v≤ V ∧ rawL1 w u≤ W ∧
      ∃ l : Fin D,2≤ l.val ∧ μ≤‖rawPair w ((aeval A (X^k*normalizedJet x))^l.val *ᵥ v) u‖) :
    ∃ (S : SquareMatrix D) (M' μ' : ℝ),M'<1 ∧ 0<μ' ∧ EndpointBound w S M' ∧
      EndpointBound w (S-A) δ ∧ (∀ i j,A i j≤ S i j) ∧ (∀ i j,0≤ S i j) ∧
      LowerWidth S 1 ∧ (∀ i j : Fin D,i.val=j.val+1→0< S i j) ∧ S^D=0 ∧
      ∀ (k : ℕ) (x : Fin D → ℂ) (v u : Fin D → ℂ),‖x‖≤ C→ Test k v u→∃ R : SquareMatrix D,
        RawFormalBall w S (X^k*normalizedJet x) R ∧ μ'≤(rawPair w (R *ᵥ v) u).re := by
  obtain ⟨L,hL,hBounds⟩ := uniform_formal_power_bounds D K C
  let B : ℝ := L*V*W/ω
  have hB : 0≤ B := by dsimp [B]; positivity
  let ε := min ((1-M)/2) (min δ (μ/(2*(B+1))))
  have hε : 0<ε := lt_min (by linarith) (lt_min hδ (div_pos hμ (by linarith)))
  have heM : ε≤(1-M)/2 := min_le_left _ _
  have heδ : ε≤δ := (min_le_right _ _).trans (min_le_left _ _)
  have heμ : ε≤μ/(2*(B+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have herr : ε*B≤μ/2 := by
    have hh := (le_div_iff₀ (show 0<2*(B+1) by linarith)).mp heμ
    have hh' : ε*B≤ε*(B+1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith only [hh,hh',show ε*(2*(B+1))=2*(ε*(B+1)) by ring]
  obtain ⟨κ,hκ,hdiff,hS⟩ := restoreMatrix_endpoint A w ω M ε hω hw hA hε
  let S := restoreMatrix A κ
  have hM' : M+ε<1 := by linarith
  have hw0 : ∀ i,0≤ w i := fun i=> hω.le.trans (hw i)
  have hg : GradedWidth A 1 1 := by intro i j hij; simp [Nat.ModEq,Nat.mod_one]
  obtain ⟨hpos,hlS,_,hsub⟩ := restoreMatrix_admissible A κ hκ hp hl hg
  have hDom : ∀ i j,A i j≤ S i j := by
    intro i j
    change A i j≤ A i j+(κ:ℂ)*forwardShift D i j
    exact le_add_of_nonneg_right (mul_nonneg (by exact_mod_cast hκ.le) (forwardShift_positive D i j))
  have hnS := rawLower_nilpotent S hlS
  have hnA := rawLower_nilpotent A hl
  let μ' := μ/(2*(L+1))
  refine ⟨S,M+ε,μ',hM',by dsimp [μ']; positivity,hS,
    endpoint_mono hw0 hdiff heδ,hDom,hpos,hlS,hsub,hnS,?_⟩
  intro k x v u hx ht
  obtain ⟨hk,hv,hu,l,hl2,hobs⟩ := hReach k x v u hx ht
  let p := X^k*normalizedJet x
  obtain ⟨hmass,hcost⟩ := hBounds k hk l.val l.isLt x hx
  have hE := rawPair_jet_power_difference w ω ε L hω hw S A
    (endpoint_mono hw0 hS hM'.le) (endpoint_mono hw0 hA hM.le) hnS hnA hdiff
    p l.val hcost v u V W hv hu
  have hE' : ‖rawPair w ((aeval S p)^l.val *ᵥ v) u-rawPair w ((aeval A p)^l.val *ᵥ v) u‖≤μ/2 := by
    exact hE.trans (by convert herr using 1 <;> dsimp [B] <;> ring)
  let z := rawPair w ((aeval S p)^l.val *ᵥ v) u
  let z₀ := rawPair w ((aeval A p)^l.val *ᵥ v) u
  have htri : ‖z₀‖≤‖z‖+‖z-z₀‖ := by
    simpa only [sub_sub_cancel] using (norm_sub_le z (z-z₀))
  have hz : μ/2≤‖z‖ := by change μ≤‖z₀‖ at hobs; change ‖z-z₀‖≤μ/2 at hE'; linarith
  let r : ℝ := (L+1)⁻¹
  let c : ℂ := (r:ℂ)*matchingPhase z
  have hr : 0< r := inv_pos.mpr (by linarith)
  have hcn : ‖c‖≤ r := by
    unfold c
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    simpa using mul_le_mul_of_nonneg_left (matchingPhase_norm z) hr.le
  have hpow : EndpointBound w ((aeval S p)^l.val) L := by
    rw [←map_pow]
    exact endpoint_mono hw0 (endpoint_eval_truncated w hw0 S (endpoint_mono hw0 hS hM'.le) hnS _) hmass
  have hnorm := endpoint_smul w ((aeval S p)^l.val) c L hpow
  have hscale : ‖c‖*L≤1 := by
    calc
      _≤ r*L := mul_le_mul_of_nonneg_right hcn hL.le
      _≤ r*(L+1) := mul_le_mul_of_nonneg_left (by linarith) hr.le
      _=1 := inv_mul_cancel₀ (by linarith)
  refine ⟨c • (aeval S p)^l.val,⟨endpoint_mono hw0 hnorm hscale,Polynomial.C c*X^l.val,?_,?_⟩,?_⟩
  · refine ⟨Polynomial.C c*X^(l.val-2),?_⟩
    rw [←mul_assoc,mul_comm (X^2) (Polynomial.C c),mul_assoc,←pow_add]
    congr 2; omega
  · simp [p,Algebra.algebraMap_eq_smul_one,Matrix.smul_mul]
  · rw [Matrix.smul_mulVec,rawPair_smul_left]
    change μ'≤(c*z).re
    rw [show c*z=(r:ℂ)*(‖z‖:ℂ) by dsimp [c]; rw [mul_assoc,matchingPhase_mul],←Complex.ofReal_mul,Complex.ofReal_re]
    have h := mul_le_mul_of_nonneg_left hz hr.le
    rw [show μ' = r*(μ/2) by dsimp [μ',r]; rw [div_mul_eq_div_div,div_eq_mul_inv (μ/2),mul_comm]]
    exact h

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: BackwardMass.lean -/

/-! The same forward finite matrix is used for the adjoint. The dual test
now supplies the left mass; the input approximation supplies the right.
No appeal to reflexivity or to adjoint transitivity at p=1 is made. -/
noncomputable section
open MeasureTheory Classical Filter Polynomial
open scoped BigOperators ENNReal Topology
namespace PositiveInvariantSubspace.LJW
variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN

theorem input_good_copy_either (p : Exponent) (hp : p.val≠⊤) (j : ℕ) (a : RawVec g j)
    (v : RawVec g (j+1)) (b : Bool) (c : ℝ) (hc : 0< c) (hc1 : c≤1)
    (ha : 3*c/4≤ rawL1 (cellWeight g j) a) (haU : rawL1 (cellWeight g j) a≤1+c/4)
    (hv : ‖rawRealize g p (j+1) (v-rawInclusion g j a)‖≤ c/8) :
    rawL1 (cellWeight g (j+1)) v≤2 ∧
    c/4≤ maskedL1 (cellWeight g (j+1)) (copyMask N hN j b) v := by
  let w := cellWeight g (j+1)
  let a' := rawInclusion g j a
  have hdiff : rawL1 w (v-a')≤ c/8 := (rawL1_le_realize_norm g p hp (j+1) _).trans hv
  have hU := rawL1_triangle_diff w v a' (fun i=>(cellWeight_pos g (j+1) i).le)
  have hEq : rawL1 w a'=rawL1 (cellWeight g j) a := rawL1_inclusion g j a
  have hL := maskedL1_triangle_diff w (copyMask N hN j b) a' v
    (fun i=>(cellWeight_pos g (j+1) i).le)
  rw [rawL1_sub_symm w a' v] at hL
  have hhalf : maskedL1 w (copyMask N hN j b) a'=rawL1 (cellWeight g j) a/2 :=
    copyMask_inclusion_half N hN j b a
  constructor <;> linarith


theorem backwardFraction_of_early_witness (p : Exponent) (hp : p.val≠⊤) (k j h : ℕ)
    (hk : 0< k) (hkj : k≤ j+1) (x : L p) (φ : L p→L[ℂ]ℂ) (hφ : ‖φ‖≤1)
    (a : RawVec g j) (z : RawVec g (j+1)) (c C α M : ℝ)
    (hc : 0< c) (hc1 : c≤1) (hC : 0< C) (hα : 0<α) (hM : 0< M)
    (ha : 3*c/4≤ rawL1 (cellWeight g j) a) (haU : rawL1 (cellWeight g j) a≤1+c/4)
    (hz : ∀ i,‖z i‖≤ C) (hz0 : ∀ i∉copyMask N hN j false,z i=0)
    (hzval : C*α≤‖φ (rawRealize g p (j+1) z)‖)
    (hcut : (1/M)^p.val.toReal⁻¹≤α/4)
    (he : ‖x-rawRealize g p j a‖^p.val.toReal≤(c/8)^p.val.toReal*(α/(4*M)))
    (hV : 2≤ nodeTestUpper j) (hW : M≤ nodeTestUpper j)
    (hlo : nodeTestLower j≤ c/4) (hhi : nodeTestLower j≤α/4)
    (hgrade : ∀ s : CopyWord h, ∃ r : ℕ,
      (∀ i, descendantVec g (j+1) h s (projectionCoords N hN p hp (j+1+h) x) i≠0→ Nat.ModEq (Nat.gcd N k) i.val r) ∧
      (∀ i, descendantVec g (j+1) h s (rawDualCoeffs N hN p (j+1+h) φ) i≠0→ Nat.ModEq (Nat.gcd N k) i.val r)) :
    α/(4*M)≤ reachFraction N hN k j h
      (rawDualCoeffs N hN p (j+1+h) φ) (projectionCoords N hN p hp (j+1+h) x) := by
  classical
  let v := fun s=> descendantVec g (j+1) h s (projectionCoords N hN p hp (j+1+h) x)
  let u := fun s=> descendantVec g (j+1) h s (rawDualCoeffs N hN p (j+1+h) φ)
  let G := fun s : CopyWord h=> rawL1 (cellWeight g (j+1)) (u s)≤ M ∧
    α/4≤ maskedL1 (cellWeight g (j+1)) (copyMask N hN j false) (u s)
  let H := fun s : CopyWord h=>‖rawRealize g p (j+1) (v s-rawInclusion g j a)‖≤ c/8
  have hG : α/(2*M)≤∑ s : CopyWord h, if G s then copyWeight h else 0 :=
    descendantDual_good N hN p hp (j+1) h φ hφ z (copyMask N hN j false) C α M hC hα hM hz hz0 hzval hcut
  have hH : (∑ s : CopyWord h, if H s then 0 else copyWeight h)≤α/(4*M) := by
    have hb := descendantInput_bad N hN p hp j h x a (c/8) (α/(4*M)) (by positivity) he
    dsimp only at hb
    simpa only [H,← not_le,ite_not] using! hb
  have hGH := intersect_good_mass (fun _ : CopyWord h=> copyWeight h) G H
    (α/(2*M)) (α/(4*M)) (fun _=>(copyWeight_pos h).le) hG hH
  have hmass : α/(4*M)≤∑ s : CopyWord h, if G s ∧ H s then copyWeight h else 0 := by
    convert hGH using 1 <;> field_simp [hM.ne'] <;> ring
  rw [reachFraction_sum]
  refine hmass.trans (Finset.sum_le_sum (fun s _=>?_))
  by_cases hs : G s ∧ H s
  · rw [if_pos hs]
    have hin := input_good_copy_either N hN p hp j a (v s) true c hc hc1 ha haU hs.2
    have hleft := hin.2
    have hright := hs.1.2
    rw [copyMask_l1] at hleft hright
    simp only [Bool.false_eq_true,if_false,if_true] at hleft hright
    have ht : CopyPowerTest (K:=stageK j) N (stepLeft N hN j) (stepRight N hN j)
        (cellWeight g (j+1)) (nodeTestLower j) (nodeTestLower j) (nodeTestUpper j) (nodeTestUpper j) k (u s) (v s) := by
      obtain ⟨r,hrv,hru⟩ := hgrade s
      exact ⟨hk,Nat.dvd_factorial hk hkj,hs.1.1.trans hW,hin.1.trans hV,hhi.trans hright,hlo.trans hleft,⟨r,hru,hrv⟩⟩
    rw [if_pos ht]
  · rw [if_neg hs]
    split <;> simp [(copyWeight_pos h).le]


end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalFiniteReach.lean -/

/-! Actual nonlinear finite Reach on the fixed separator geometry. The
large physical scale and the final restoration are chosen independently
of the jet and vector tests. This source has not been compiled. -/
noncomputable section
open Polynomial
open scoped BigOperators Matrix ComplexOrder
namespace PositiveInvariantSubspace.LJW
namespace SeparatorData
variable {d b K : ℕ} (P : SeparatorData d b K)

theorem finite_formal_reach (N C Lmin : ℕ) (hNone : N=1) (hN : 0< N) (hK : 0< K)
    (hD : d+b≤ K*C) (hlen : P.len=fun i=> gradedLength N K C i.val)
    (hlo : ∀ i : Fin K,Lmin≤ P.len i) (hdL : d≤ Lmin) (hbL : b≤ Lmin)
    (h2K : 2*K≤ Lmin) (hd : N∣d-1) (hp : N∣P.pad)
    (hA : LowerWidth P.A 1) (hB : LowerWidth P.B 1)
    (gA : GradedWidth P.A N 1) (gB : GradedWidth P.B N 1)
    (posA : ∀ i j,0≤ P.A i j) (posB : ∀ i j,0≤ P.B i j)
    (subA : ∀ i j : Fin d,i.val=j.val+1→0< P.A i j)
    (subB : ∀ i j : Fin b,i.val=j.val+1→0< P.B i j)
    (w : Fin (P.dimension N)→ℝ) (ω M δ a c V W J : ℝ)
    (hω : 0<ω) (hw : ∀ i,ω≤ w i) (hM : M<1) (hδ : 0<δ)
    (ha : 0< a) (hc : 0< c) (hV : 0≤ V) (hW : 0≤ W)
    (endA : EndpointBound (fun i=> w (P.layoutEmbedding N hN (P.oldV i))) P.A M)
    (endB : EndpointBound (fun i=> w (P.layoutEmbedding N hN (P.newV i))) P.B M) :
    ∃ (S : SquareMatrix (P.dimension N)) (M' μ : ℝ), M'<1 ∧ 0<μ ∧
      EndpointBound w S M' ∧ EndpointBound w (S-P.baseMatrix N hN) δ ∧
      (∀ i j,P.baseMatrix N hN i j≤ S i j) ∧ (∀ i j,0≤ S i j) ∧
      LowerWidth S 1 ∧ (∀ i j : Fin (P.dimension N),i.val=j.val+1→0< S i j) ∧
      S^(P.dimension N)=0 ∧
      ∀ (k : ℕ) (x : Fin (P.dimension N) → ℂ) (v u : Fin (P.dimension N) → ℂ),‖x‖≤ J→ P.PowerTest N hN w a c V W k v u→
        ∃ Z : SquareMatrix (P.dimension N),RawFormalBall w S (X^k*normalizedJet x) Z ∧
          μ≤(rawPair w (Z *ᵥ v) u).re := by
  have hwn : ∀ i,0≤ w i := fun i=> hω.le.trans (hw i)
  let total := 1+∑ j,w j
  have ht : 0< total := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => hwn i)
  let U := max 1 J
  have hU : 1≤ U := le_max_left _ _
  obtain ⟨Q,hQ,m,hm,hReach⟩ := P.uniform_jet_physical_reach N C Lmin hNone hN hK hD hlen hlo hdL hbL
    hA hB (fun i j h=>(subA i j h).ne') (fun i j h=>(subB i j h).ne')
    (a/total) c (V/ω) W U (div_pos ha ht) hc (div_nonneg hV hω.le) hW hU
  let G := P.withQ Q
  let e := min (δ/2) ((1-M)/4)
  have he : 0< e := lt_min (by linarith) (by linarith)
  have heδ : e≤δ/2 := min_le_left _ _
  have heM : e≤(1-M)/4 := min_le_right _ _
  let B := G.chainBudget N w ω
  have hB0 : 0≤ B := G.chainBudget_nonneg N w ω hQ
  let D := P.dimension N
  let E := 4*(D:ℝ)*(((D:ℝ)*U)^D)*((K:ℝ)+1/2)
  let R := max (max 1 E) ((B+1)/e)
  have hR : 1≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRE : E≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hRp : 0< R := zero_lt_one.trans_le hR
  have hRe : B/R≤ e := by
    rw [div_le_iff₀ hRp]
    have hh := (div_le_iff₀ he).mp (le_max_right (max 1 E) ((B+1)/e))
    linarith
  have hbaseG : G.baseMatrix N hN = P.baseMatrix N hN := by
    let e : P.Vertex ↪ Fin (P.dimension N) := G.layoutEmbedding N hN
    have heq : e = P.layoutEmbedding N hN := by
      ext i
      rcases i with i | a | i | i <;> rfl
    have hblock : G.blockGraph = P.blockGraph := by
      ext i j
      rcases i with i | a | i | i <;> rcases j with j | c | j | j <;> rfl
    change paddedMatrix e (G.blockGraph : Matrix P.Vertex P.Vertex ℂ) = _
    rw [heq, hblock]
    rfl
  let A : SquareMatrix (P.dimension N) := G.physicalMatrix N hN R
  have hclose : EndpointBound w (A-P.baseMatrix N hN) e := by
    have h := G.physical_close N hN w ω hω hw hQ R hRp
    erw [← hbaseG]
    exact endpoint_mono hwn h hRe
  have hbase := P.base_endpoint N hN w hwn M endA endB
  have hbound : EndpointBound w A (M+e) := by
    have h := endpoint_add w hwn (P.baseMatrix N hN) (A-P.baseMatrix N hN) M e hbase hclose
    rw [show P.baseMatrix N hN+(A-P.baseMatrix N hN)=A by abel] at h
    exact h
  have hme : M+e<1 := by linarith
  have hpos := G.physical_positive N hN R hRp (zero_le_one.trans hQ) posA posB
  have hdom : ∀ i j,P.baseMatrix N hN i j≤ A i j := by
    intro i j
    erw [←hbaseG]
    change G.baseMatrix N hN i j≤ G.physicalMatrix N hN R i j
    rw [G.physical_decompose N hN R hRp]
    have hr : (0:ℂ)≤((R⁻¹:ℝ):ℂ) := by exact_mod_cast inv_nonneg.mpr hRp.le
    exact le_add_of_nonneg_right (mul_nonneg hr (paddedMatrix_positive _ _
      (G.chainGraph_positive (zero_le_one.trans hQ)) i j))
  have hlength : ∀ i,N∣G.len i := by intro i; rw [show G.len=P.len by rfl,hlen]; exact gradedLength_dvd _ _ _ _
  obtain ⟨hl,hg⟩ := G.physical_lower_graded N hN hd hp hlength hA hB gA gB R
  let m0 := m/R^(P.dimension N-1)
  have hm0 : 0< m0 := div_pos hm (pow_pos hRp _)
  have htest : ∀ (k : ℕ) (x : Fin (P.dimension N) → ℂ) (v u : Fin (P.dimension N) → ℂ),‖x‖≤ J→ P.PowerTest N hN w a c V W k v u→
      k≤ K ∧ rawL1 w v≤ V ∧ rawL1 w u≤ W ∧ ∃ l : Fin (P.dimension N),2≤ l.val ∧
        m0≤‖rawPair w ((aeval A (X^k*normalizedJet x))^l.val *ᵥ v) u‖ := by
    intro k x v u hx htst
    obtain ⟨hk,hkK,hv,hu,hvl,hur,r,hvg,hug⟩ := htst
    let y := weightedOutput w u
    have hleft : a/total≤ coeffL1 (fun i : Fin d=> v (P.layoutEmbedding N hN (P.oldV i))) :=
      P.left_coeff_lower N hN w ω hω hw v a hvl
    have hright : c≤ coeffL1 (fun i : Fin b=> y (P.layoutEmbedding N hN (P.newV i))) := by
      change c≤ coeffL1 (weightedOutput (fun i=> w (P.layoutEmbedding N hN (P.newV i)))
        (fun i=> u (P.layoutEmbedding N hN (P.newV i))))
      rw [weightedOutput_coeffL1 _ _ (fun i=> hwn _)]
      exact hur
    have hvi (i : Internal P.len) : ‖v (P.layoutEmbedding N hN (P.intV i))‖≤ V/ω :=
      (rawL1_entry_bound w ω hω hw v _).trans (div_le_div_of_nonneg_right hv hω.le)
    have hyi (i : Internal P.len) : ‖y (P.layoutEmbedding N hN (P.intV i))‖≤ W :=
      (weightedOutput_point w u hwn _).trans hu
    obtain ⟨n,hnk,hnL,hnm⟩ := hReach R hR hRE k hk hkK (normalizedJet x)
      (normalizedJet_const x) (fun j _=> normalizedJet_bound x J hx j) v y hleft hright hvi hyi
    have hkK' := Nat.le_of_dvd hK hkK
    have hl2 : 2≤ n.val/k := (Nat.le_div_iff_mul_le hk).mpr
      ((Nat.mul_le_mul_left 2 hkK').trans (h2K.trans hnL))
    refine ⟨hkK',hv,hu,⟨n.val/k,(Nat.div_le_self _ _).trans_lt n.isLt⟩,hl2,?_⟩
    rw [P.physicalMatrixAt_eq] at hnm
    rw [rawPair_weightedOutput]
    exact hnm
  obtain ⟨S,M',μ',hM',hμ',hS,hSA,hAS,hposS,hLS,hsubS,hnilS,hFinal⟩ :=
    restore_uniform_formal_reach (K:=K) A w ω (M+e) (δ/2) m0 V W J hω hw hme (by linarith)
      hm0 hV hW hbound hpos hl (P.PowerTest N hN w a c V W) htest
  have hsum : EndpointBound w (S-P.baseMatrix N hN) δ := by
    have h := endpoint_add w hwn (S-A) (A-P.baseMatrix N hN) (δ/2) e hSA hclose
    rw [show (S-A)+(A-P.baseMatrix N hN)=S-P.baseMatrix N hN by abel] at h
    exact endpoint_mono hwn h (by linarith)
  exact ⟨S,M',μ',hM',hμ',hS,hsum,fun i j=>(hdom i j).trans (hAS i j),
    hposS,hLS,hsubS,hnilS,hFinal⟩

end SeparatorData
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: BackwardGoodMass.lean -/

/-! Actual arbitrary-vector adjoint windows, including p=1. -/
noncomputable section
open MeasureTheory Classical Filter Polynomial
open scoped BigOperators ENNReal Topology
namespace PositiveInvariantSubspace.LJW
variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN

theorem firstHit_backward_window (p : Exponent) (hp : p.val≠⊤) (k : ℕ) (hk : 0< k)
    (x : L p) (φ : L p→L[ℂ]ℂ) (hx : ‖x‖=1) (hφ : ‖φ‖=1)
    (hgrade : ∀ j h (s : CopyWord h), ∃ r : ℕ,
      (∀ i,descendantVec g (j+1) h s (projectionCoords N hN p hp (j+1+h) x) i≠0→ Nat.ModEq (Nat.gcd N k) i.val r) ∧
      (∀ i,descendantVec g (j+1) h s (rawDualCoeffs N hN p (j+1+h) φ) i≠0→ Nat.ModEq (Nat.gcd N k) i.val r)) :
    FixedReachWindow ((powerLimit N hN p hp true)^k) (rawProjection g p hp)
      (fun n=> nodeGamma N hN (powerNodes N hN n)) x φ := by
  classical
  obtain ⟨C,α,hC,hα,hprobe⟩ := uniform_late_half_probe g p hp φ hφ false
  obtain ⟨M,hM,hcut⟩ := firstHit_dual_cutoff p hp α hα
  have hM0 : 0< M := by linarith
  let ρ : ℝ := α/(4*M)
  have hρ : 0<ρ := by unfold ρ; positivity
  let c := ‖intoOne p x‖
  have hc : 0< c := by
    apply norm_pos_iff.mpr
    intro hz
    have hzero : x=0 := intoOne_injective p (by rw [hz,map_zero])
    rw [hzero,norm_zero] at hx
    norm_num at hx
  have hc1 : c≤1 := (intoOneLinear_bound p x).trans hx.le
  let r := p.val.toReal
  have hr : 0< r := lt_of_lt_of_le zero_lt_one (finiteExponent_ge_one p hp)
  let ε : ℝ := min (c/4) ((c/8)*ρ^r⁻¹)
  have hε : 0<ε := lt_min (by linarith) (by positivity)
  have hproj : ∀ᶠ n in atTop, ‖x-rawProjection g p hp n x‖<ε := by
    have ht := ((tendsto_const_nhds (x:=x)).sub (rawProjection_tendsto g p hp x)).norm
    rw [sub_self,norm_zero] at ht
    exact ht.eventually (gt_mem_nhds hε)
  obtain ⟨n1,hn1⟩ := eventually_atTop.1 hproj
  have hdy : Tendsto (fun n:ℕ=>2*dyadic (n+1+4)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n:ℕ=> dyadic (n+1+4)) atTop (𝓝 0) := by
      unfold dyadic
      simpa [Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num)).comp (tendsto_add_atTop_nat 5)
    simpa only [mul_zero] using (tendsto_const_nhds (x:=(2:ℝ))).mul ht
  obtain ⟨n2,hn2⟩ := eventually_atTop.1 (hdy.eventually (gt_mem_nhds (by linarith : 0<ρ/4)))
  obtain ⟨n3,hn3⟩ := exists_nat_ge (max M (max (4/c) (4/α)))
  let n0 := max k (max n1 (max n2 n3))
  obtain ⟨j,hj,z,hz,hz0,hzval⟩ := hprobe n0
  have hj1 : n1≤ j := by unfold n0 at hj; omega
  have hj2 : n2≤ j := by unfold n0 at hj; omega
  have hj3 : n3≤ j := by unfold n0 at hj; omega
  have hkj : k≤ j+1 := by unfold n0 at hj; omega
  have hjr : (n3:ℝ)≤ j := by exact_mod_cast hj3
  have hMbound : M≤ nodeTestUpper j := by
    have h := (le_max_left M (max (4/c) (4/α))).trans (hn3.trans hjr)
    unfold nodeTestUpper
    linarith
  have hVbound : (2:ℝ)≤ nodeTestUpper j := by unfold nodeTestUpper; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hjpos : 0<(j:ℝ)+4 := by positivity
  have hclow : nodeTestLower j≤ c/4 := by
    have h := (le_max_left (4/c) (4/α)).trans ((le_max_right M _).trans (hn3.trans hjr))
    unfold nodeTestLower
    apply (div_le_iff₀ hjpos).mpr
    have hmul := (div_le_iff₀ hc).mp h
    nlinarith
  have halow : nodeTestLower j≤α/4 := by
    have h := (le_max_right (4/c) (4/α)).trans ((le_max_right M _).trans (hn3.trans hjr))
    unfold nodeTestLower
    apply (div_le_iff₀ hjpos).mpr
    have hmul := (div_le_iff₀ hα).mp h
    nlinarith
  let a := projectionCoords N hN p hp j x
  have ha : rawRealize g p j a=rawProjection g p hp j x := (projectionCoords_spec N hN p hp j x).symm
  have herr : ‖x-rawRealize g p j a‖≤ε := by rw [ha]; exact (hn1 j hj1).le
  have hanorm : ‖rawRealize g p j a‖≤1 := by
    rw [ha]
    exact ((rawProjection g p hp j).le_opNorm x).trans (by rw [hx,mul_one]; exact (rawProjection_spec g p hp j).2)
  have haU : rawL1 (cellWeight g j) a≤1+c/4 := by
    have h := (rawL1_le_realize_norm g p hp j a).trans hanorm
    linarith
  have hal1 : 3*c/4≤ rawL1 (cellWeight g j) a := by
    rw [rawL1_eq_oneNorm,←intoOne_realize g p j a]
    have h := norm_add_le (intoOne p x-intoOne p (rawRealize g p j a)) (intoOne p (rawRealize g p j a))
    rw [sub_add_cancel,←map_sub] at h
    have hb := intoOneLinear_bound p (x-rawRealize g p j a)
    have he := herr.trans (min_le_left _ _)
    change c≤_ at h
    change ‖intoOne p (x-rawRealize g p j a)‖ ≤ _ at hb
    linarith only [h, hb, he]
  have herrpow : ‖x-rawRealize g p j a‖^r≤(c/8)^r*ρ := by
    calc
      _ ≤ ((c/8)*ρ^r⁻¹)^r := Real.rpow_le_rpow (norm_nonneg _) (herr.trans (min_le_right _ _)) hr.le
      _ = _ := by rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ.le _),←Real.rpow_mul hρ.le,inv_mul_cancel₀ hr.ne',Real.rpow_one]
  apply backwardWindow_of_fraction N hN p hp k j hk hkj x φ ρ hρ (hn2 j hj2).le
  intro h
  exact backwardFraction_of_early_witness N hN p hp k j h hk hkj x φ hφ.le a z c C α M
    hc hc1 hC hα hM0 hal1 haU hz (by rw [←halfCells_copyMask N hN j false]; exact hz0)
    (by simpa [mul_comm C α] using hzval) hcut herrpow hVbound hMbound hclow halow (hgrade j h)

/-- All forward coprime powers on every actual finite-p Lebesgue space.
No grade support assumptions are left for this theorem. It concerns the
concrete powerLimit constructed in work20, not a new abstract tower.
The source has not yet been compiled. -/
theorem powerLimit_backward_coprime_transitive (p : Exponent) (hp : p.val≠⊤) (k : ℕ)
    (hk : 0< k) (hcop : Nat.Coprime k N) : TransitiveAt p ((powerLimit N hN p hp true)^k) := by
  apply transitiveAt_of_fixed_reach_windows p _ (rawProjection g p hp) (fun n=> nodeGamma N hN (powerNodes N hN n))
  · intro n
    exact (rawProjection_spec g p hp n).2
  · intro x
    simpa only [sub_self,norm_zero] using ((tendsto_const_nhds (x:=x)).sub (rawProjection_tendsto g p hp x)).norm
  · exact powerGamma_tendsto N hN
  · intro x φ hx hφ
    apply firstHit_backward_window N hN p hp k hk x φ hx hφ
    intro j h s
    have hg : Nat.gcd N k=1 := by exact hcop.symm.gcd_eq_one
    refine ⟨0,?_,?_⟩ <;> intro i _ <;> simp [hg,Nat.ModEq,Nat.mod_one]


end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalActualStep.lean -/

/-! Simultaneous finite step for the bounded normalized formal series family.
The two compactness radii are taken in the correct order: all primitive-root
orders first, then all polynomial perturbation radii at the fixed coupling.
The resulting matrix supplies BOTH the actual nonlinear ideal Split and Reach.
Uncompiled proof-body source. -/
noncomputable section
open Polynomial
open scoped BigOperators Matrix ComplexOrder
namespace PositiveInvariantSubspace.LJW

/-- A concrete small companion coupling may also be required to fall below
a radius already chosen for the entire finite family of Split tests. -/
theorem rawCompanion_small_below {m d : ℕ} (t : SquareMatrix d) (w : Fin m×Fin d→ℝ)
    (ω : ℝ) (hω : 0<ω) (hw : ∀ i,ω≤ w i) (ε η₀ : ℝ) (hε : 0<ε) (hη₀ : 0<η₀) :
    ∃ η : ℝ,0<η ∧ η≤η₀ ∧ EndpointBound w (rawCompanion m t η-rawCompanion m t 0) (ε/2) := by
  obtain ⟨a,ha,hbound⟩ := rawCompanion_small t w ω hω hw ε hε
  let η := min a η₀
  have hη : 0<η := lt_min ha hη₀
  let r : ℝ := η/a
  have hr : 0≤ r := div_nonneg hη.le ha.le
  have hr1 : r≤1 := (div_le_one ha).mpr (min_le_left _ _)
  have hra : (r:ℂ)*(a:ℂ)=(η:ℂ) := by
    exact_mod_cast (div_mul_cancel₀ η ha.ne')
  have hs := endpoint_smul w (rawCompanion m t a-rawCompanion m t 0) (r:ℂ) (ε/2) hbound
  rw [rawCompanion_diff,smul_smul,hra,←rawCompanion_diff,Complex.norm_real,Real.norm_of_nonneg hr] at hs
  exact ⟨η,hη,min_le_right _ _,endpoint_mono (fun i=> hω.le.trans (hw i)) hs
    (mul_le_of_le_one_left (by positivity) hr1)⟩

section Family
variable {D d m : ℕ} (e : Fin d↪Fin D) (f : Fin (d*m)↪Fin D)

/-- Precisely the property of the two actual nonlinear unit balls required
at a single finite stage. The argument x is shared by both old balls and
by the new ball; it is not changed when forming the two copies. -/
def FormalSplitAt (hm : 0< m) (t : SquareMatrix d) (w : Fin D→ℝ) (J γ : ℝ)
    (S : SquareMatrix D) (k : ℕ) : Prop :=
  ∀ x : Fin D→ℂ,‖x‖≤ J→∀ A B : SquareMatrix d,
    RawFormalBall (fun i=> w (e i)) t (X^k*normalizedJet x) A→
    RawFormalBall (fun i=> w (plusCopy f hm i)) t (X^k*normalizedJet x) B→
    ∃ Z : SquareMatrix D,RawFormalBall w S (X^k*normalizedJet x) Z ∧
      EndpointBound w (Z-(paddedMatrix e A+paddedMatrix (plusCopy f hm) B)) γ

theorem uniform_formal_split_all (hsep : ∀ i j,e i≠f j) (hm : 2≤ m) (hd : 0< d) (hdm : d≤ m)
    (hD : m*d≤ D) (K : ℕ) (hmK : K∣m-1) (t : SquareMatrix d) (ht : LowerWidth t 1)
    (hs : ∀ i j : Fin d,i.val=j.val+1→ t i j≠0)
    (w : Fin D→ℝ) (ω J γ : ℝ) (hω : 0<ω) (hw : ∀ i,ω≤ w i) (hγ : 0<γ) :
    ∃ η₀ : ℝ,0<η₀ ∧ ∀ η : ℝ,0<η→η≤η₀→ EndpointBound w (companionBase e f t η) 1→
      ∃ ε : ℝ,0<ε ∧ ∀ S : SquareMatrix D,S^D=0→ EndpointBound w S 1→
        EndpointBound w (S-companionBase e f t η) ε→
        ∀ k,0< k→ k∣K→ k≤ K→ FormalSplitAt e f (show 0< m by omega) t w J γ S k := by
  let s := (Finset.range (K+1)).filter (fun k=>0< k ∧ k∣K)
  let P := fun k η=> EndpointBound w (companionBase e f t η) 1→
    ∃ ε : ℝ,0<ε ∧ ∀ S : SquareMatrix D,S^D=0→ EndpointBound w S 1→
      EndpointBound w (S-companionBase e f t η) ε→
        FormalSplitAt e f (show 0< m by omega) t w J γ S k
  have h : ∀ k∈s,∃ b : ℝ,0< b ∧ ∀ η,0<η→η≤ b→ P k η := by
    intro k hk
    have hk0 : 0< k := (Finset.mem_filter.mp hk).2.1
    have hkK : k∣K := (Finset.mem_filter.mp hk).2.2
    exact uniform_formal_split e f hsep hm hd hdm hD k hk0 (hkK.trans hmK)
      (Complex.isPrimitiveRoot_exp k hk0.ne') t ht hs w ω J γ hω hw hγ
  obtain ⟨η₀,hη₀,hAll⟩ := finite_common_radius s P h
  refine ⟨η₀,hη₀,?_⟩
  intro η hη hηle hV
  let Q := fun k ε=>∀ S : SquareMatrix D,S^D=0→ EndpointBound w S 1→
      EndpointBound w (S-companionBase e f t η) ε→
        FormalSplitAt e f (show 0< m by omega) t w J γ S k
  have hQ : ∀ k∈s,∃ b : ℝ,0< b ∧ ∀ ε,0<ε→ε≤ b→ Q k ε := by
    intro k hk
    obtain ⟨b,hb,hp⟩ := hAll η hη hηle k hk hV
    refine ⟨b,hb,?_⟩
    intro ε he heb S hn hs hclose
    exact hp S hn hs (endpoint_mono (fun i=> hω.le.trans (hw i)) hclose heb)
  obtain ⟨ε,hε,hAll'⟩ := finite_common_radius s Q hQ
  refine ⟨ε,hε,?_⟩
  intro S hn hs hclose k hk hkK hkLe
  exact hAll' ε hε le_rfl k (by simp [s,show k< K+1 by omega,hk,hkK]) S hn hs hclose

end Family

/-- The ungraded finite step on precisely the geometry used by the existing
Lebesgue cell tower. The coefficient bound is chosen only AFTER its dimension
is known. No assumption that a nonlinear ideal ball is already split or
that nonlinear observations separate full-space vectors is made. -/
theorem actual_formal_step {d m K : ℕ} (hd : 0< d) (hm : 2≤ m) (hdm : d≤ m)
    (hK : 0< K) (hmK : K∣m-1) (t : SquareMatrix d) (ht : LowerWidth t 1)
    (pt : ∀ i j,0≤ t i j) (st : ∀ i j : Fin d,i.val=j.val+1→0< t i j)
    (wold : Fin d→ℝ) (M δ γ a c V W J : ℝ)
    (hM : M<1) (htM : EndpointBound wold t M) (hδ : 0<δ) (hγ : 0<γ)
    (ha : 0< a) (hc : 0< c) (hV : 0≤ V) (hW : 0≤ W)
    (w : Fin ((powerGeometry d m 1 K hd (by omega) zero_lt_one hK).dimension 1)→ℝ)
    (ω : ℝ) (hω : 0<ω) (hw : ∀ i,ω≤ w i)
    (hwleft : ∀ i,w ((powerGeometry d m 1 K hd (by omega) zero_lt_one hK).oldEmbedding 1 zero_lt_one i)=wold i/2)
    (hwright : ∀ i,w (plusCopy ((powerGeometry d m 1 K hd (by omega) zero_lt_one hK).newEmbedding 1 zero_lt_one)
      (show 0< m by omega) i)=wold i/2) :
    let P := powerGeometry d m 1 K hd (show 0< m by omega) zero_lt_one hK
    let e := P.oldEmbedding 1 zero_lt_one
    let f := P.newEmbedding 1 zero_lt_one
    let eplus := plusCopy f (show 0< m by omega)
    ∃ (S : SquareMatrix (P.dimension 1)) (M' μ : ℝ),M'<1 ∧ 0<μ ∧
      EndpointBound w S M' ∧ EndpointBound w (S-twoCopyBase e f (show 0< m by omega) t) δ ∧
      (∀ i j,twoCopyBase e f (show 0< m by omega) t i j≤ S i j) ∧
      (∀ i j,0≤ S i j) ∧ LowerWidth S 1 ∧
      (∀ i j : Fin (P.dimension 1),i.val=j.val+1→0< S i j) ∧ S^(P.dimension 1)=0 ∧
      (∀ (k : ℕ) (x : Fin (P.dimension 1) → ℂ) (v u : Fin (P.dimension 1) → ℂ),‖x‖≤ J→ CopyPowerTest (K:=K) 1 e eplus w a c V W k v u→
        ∃ Z : SquareMatrix (P.dimension 1),RawFormalBall w S (X^k*normalizedJet x) Z ∧
          μ≤(rawPair w (Z *ᵥ v) u).re) ∧
      (∀ k,0< k→ k∣K→∀ x : Fin (P.dimension 1)→ℂ,‖x‖≤ J→∀ A B : SquareMatrix d,
        RawFormalBall wold t (X^k*normalizedJet x) A→ RawFormalBall wold t (X^k*normalizedJet x) B→
        ∃ Z : SquareMatrix (P.dimension 1),RawFormalBall w S (X^k*normalizedJet x) Z ∧
          EndpointBound w (Z-(paddedMatrix e A+paddedMatrix eplus B)) γ) := by
  dsimp only
  let hm0 : 0< m := by omega
  let P := powerGeometry d m 1 K hd hm0 zero_lt_one hK
  let D := P.dimension 1
  let e := P.oldEmbedding 1 zero_lt_one
  let f := P.newEmbedding 1 zero_lt_one
  let eplus := plusCopy f hm0
  have hsep : ∀ i j,e i≠f j := P.embeddings_separate 1 zero_lt_one
  have hsepplus := plusCopy_separate e f hsep hm0
  have hw0 : ∀ i,0≤ w i := fun i=> hω.le.trans (hw i)
  have hweightl : (fun i=> w (e i))=(fun i=> wold i/2) := funext hwleft
  have hweightr : (fun i=> w (eplus i))=(fun i=> wold i/2) := funext hwright
  have htL : EndpointBound (fun i=> w (e i)) t M := by rw [hweightl]; exact endpoint_weight_half wold t M htM
  have htR : EndpointBound (fun i=> w (eplus i)) t M := by rw [hweightr]; exact endpoint_weight_half wold t M htM
  let X0 := twoCopyBase e f hm0 t
  have hX : EndpointBound w X0 M := paddedPair_endpoint e eplus hsepplus w hw0 t t M htL htR
  have hdim : m*d≤ D := by
    change m*d≤ P.dimension 1
    simp only [SeparatorData.dimension,Nat.mul_comm m d]
    omega
  obtain ⟨η₀,hη₀,hsplit⟩ := uniform_formal_split_all e f hsep hm hd hdm hdim K hmK t ht
    (fun i j h=>(st i j h).ne') w ω J γ hω hw hγ
  let ε := min δ ((1-M)/2)
  have hε : 0<ε := lt_min hδ (by linarith)
  have hεδ : ε≤δ := min_le_left _ _
  have hεM : ε≤(1-M)/2 := min_le_right _ _
  let wr : Fin m×Fin d→ℝ := fun i=> w (f (companionOrder m d i))
  obtain ⟨η,hη,hηle,hηraw⟩ := rawCompanion_small_below t wr ω hω (fun i=> hw _) ε η₀ hε hη₀
  let B := orderedCompanion m t η
  have gt : GradedWidth t 1 1 := by intro i j hij; simp [Nat.ModEq,Nat.mod_one]
  have hmN : Nat.ModEq 1 m 1 := by simp [Nat.ModEq,Nat.mod_one]
  obtain ⟨posB,lowerB,gradeB,subB⟩ := orderedCompanion_admissible hm hmN t η hη ht gt pt st
  have hηord : EndpointBound (fun i=> w (f i)) (B-orderedCompanion m t 0) (ε/2) := by
    have hh := transported_endpoint (companionOrder m d) (fun i=> w (f i))
      (rawCompanion m t η-rawCompanion m t 0) (ε/2) hηraw
    convert hh using 1
    ext i j; rfl
  have hB0 : EndpointBound (fun i=> w (f i)) (orderedCompanion m t 0) M := by
    rw [orderedCompanion_zero hm0]
    exact paddedMatrix_endpoint (firstCopy hm0) (fun i=> w (f i)) (fun i=> hw0 _) t M htR
  have hB : EndpointBound (fun i=> w (f i)) B (M+ε/2) := by
    have hh := endpoint_add (fun i=> w (f i)) (fun i=> hw0 _) _ _ M (ε/2) hB0 hηord
    rw [show orderedCompanion m t 0+(B-orderedCompanion m t 0)=B by abel] at hh
    exact hh
  let V0 := companionBase e f t η
  have hVclose : EndpointBound w (V0-X0) (ε/2) := by
    rw [companionBase_difference e f hm0 t η]
    exact paddedMatrix_endpoint f w hw0 _ _ hηord
  have hV0 : EndpointBound w V0 (M+ε/2) :=
    paddedPair_endpoint e f hsep w hw0 t B _ (endpoint_mono (fun i=> hw0 _) htL (by linarith)) hB
  have hVstrict : M+ε/2<1 := by linarith
  have hVcontract := endpoint_mono hw0 hV0 hVstrict.le
  obtain ⟨ε₁,hε₁,hpatch⟩ := hsplit η hη hηle hVcontract
  let P1 := P.withEnds t B ht lowerB
  have hbase : P1.baseMatrix 1 zero_lt_one=V0 := by rw [P1.baseMatrix_eq_pair]; rfl
  let δ1 := min ε₁ (δ/2)
  have hδ1 : 0<δ1 := lt_min hε₁ (by linarith)
  let C := separatorC d (d*m) K
  have hC : C≤ K*C := by simpa using Nat.mul_le_mul_right C (show 1≤ K by omega)
  have hdc : d+d*m≤ K*C := (show d+d*m≤ C by dsimp [C,separatorC]; omega).trans hC
  have hlen : P1.len=fun i=> gradedLength 1 K C i.val := rfl
  have hlo : ∀ i : Fin K,C≤ P1.len i := fun i=> separatorC_le_length d (d*m) 1 K zero_lt_one hK i.val
  obtain ⟨S,M',μ,hM',hμ,hS,hSV,hDom,hpos,hLower,hsub,hnil,hReach⟩ :=
    P1.finite_formal_reach 1 C C rfl zero_lt_one hK hdc hlen hlo
      (by dsimp [C,separatorC]; omega) (by dsimp [C,separatorC]; omega)
      (by dsimp [C,separatorC]; omega) (by simp) (by simp)
      ht lowerB gt gradeB pt posB st subB w ω (M+ε/2) δ1 a c V W J
      hω hw hVstrict hδ1 ha hc hV hW (endpoint_mono (fun i=> hw0 _) htL (by linarith)) hB
  rw [hbase] at hSV hDom
  change SquareMatrix D at S
  have hSX : EndpointBound w (S-X0) δ := endpoint_mono hw0
    (endpoint_triangle w hw0 S V0 X0 δ1 (ε/2) hSV hVclose)
    (by have := min_le_right ε₁ (δ/2); linarith)
  have hDomX : ∀ i j,X0 i j≤ S i j := by
    intro i j
    unfold X0
    rw [←companionBase_zero e f hm0 t]
    exact (add_le_add_right (paddedMatrix_mono f (orderedCompanion m t 0) B
      (orderedCompanion_dominates_zero t η hη.le pt) i j) _).trans (hDom i j)
  refine ⟨S,M',μ,hM',hμ,hS,hSX,hDomX,hpos,hLower,hsub,hnil,?_,?_⟩
  · intro k x v u hx htest
    obtain ⟨hk,hkK,hv,hu,hleft,hright,r,hvG,huG⟩ := htest
    have hright' : c≤ rawL1 (fun i=> w (f i)) (fun i=> u (f i)) := hright.trans
      (rawL1_subembedding (firstCopy hm0) (fun i=> w (f i)) (fun i=> u (f i)) (fun i=> hw0 _))
    exact hReach k x v u hx ⟨hk,hkK,hv,hu,hleft,hright',r,hvG,huG⟩
  · intro k hk hkK x hx A B hA hB
    have hA' : RawFormalBall (fun i=> w (e i)) t (X^k*normalizedJet x) A := by
      rw [hweightl]; exact ⟨endpoint_weight_half wold A 1 hA.1,hA.2⟩
    have hB' : RawFormalBall (fun i=> w (eplus i)) t (X^k*normalizedJet x) B := by
      rw [hweightr]; exact ⟨endpoint_weight_half wold B 1 hB.1,hB.2⟩
    exact hpatch S hnil (endpoint_mono hw0 hS hM'.le)
      (endpoint_mono hw0 hSV (min_le_left _ _)) k hk hkK (Nat.le_of_dvd hK hkK) x hx A B hA' hB'

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: StableGrade.lean -/

/-! The grading is a measurable labeling of the actual nonatomic interval.
An old coordinate's residue is unchanged by either child embedding. -/
noncomputable section
open MeasureTheory Classical Filter
open scoped BigOperators ENNReal Topology
namespace PositiveInvariantSubspace.LJW
variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN

theorem powerSlot_grade (n : ℕ) (i : Fin ((g).d n)) (b : Bool) :
    Nat.ModEq N ((g).slots n (.inl (i,b))).val i.val := by
  cases b
  · rw [show (g).slots n (.inl (i,false))=stepLeft N hN n i from powerSlots_left N hN n i]
    exact stepLeft_grade N hN n i
  · rw [show (g).slots n (.inl (i,true))=stepRight N hN n i from powerSlots_right N hN n i]
    exact stepRight_grade N hN n i

theorem descendant_grade (n h : ℕ) (s : CopyWord h) (i : Fin ((g).d n)) :
    Nat.ModEq N (descendant g n h s i).val i.val := by
  induction h with
  | zero => exact Nat.ModEq.refl _
  | succ h ih =>
    rcases s with ⟨a,b⟩
    exact (powerSlot_grade N hN (n+h) (descendant g n h a i) b).trans (ih a)

/-- Every point in a parent cell lies in a child of the same grade. -/
theorem cell_later_grade (n h : ℕ) (i : Fin ((g).d n)) (x : unitInterval)
    (hx : x∈(towerCell g n i).carrier) :
    ∃ j : Fin ((g).d (n+h)),x∈(towerCell g (n+h) j).carrier ∧ Nat.ModEq N j.val i.val := by
  induction h with
  | zero => exact ⟨i,hx,Nat.ModEq.refl _⟩
  | succ h ih =>
    obtain ⟨j,hj,hgrade⟩ := ih
    obtain ⟨b,hb,-⟩ := half_unique_inside (towerCell g (n+h) j) (show cellInside _ (x:ℝ) from hj)
    refine ⟨(g).slots (n+h) (.inl (j,b)),?_,(powerSlot_grade N hN (n+h) j b).trans hgrade⟩
    erw [towerCell_old]
    exact hb

/-- Simultaneous membership in cells of different levels forces equal
residues. This is what makes the eventual labeling well-defined. -/
theorem intersecting_cells_grade (n m : ℕ) (i : Fin ((g).d n)) (j : Fin ((g).d m))
    (x : unitInterval) (hi : x∈(towerCell g n i).carrier) (hj : x∈(towerCell g m j).carrier) :
    Nat.ModEq N i.val j.val := by
  have common (a b : ℕ) (hab : a≤ b) (u : Fin ((g).d a)) (v : Fin ((g).d b))
      (hu : x∈(towerCell g a u).carrier) (hv : x∈(towerCell g b v).carrier) :
      Nat.ModEq N u.val v.val := by
    obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le hab
    obtain ⟨w,hw,he⟩ := cell_later_grade N hN a h u x hu
    have hwv : w=v := by
      by_contra hn
      exact Set.disjoint_left.mp ((towerCells_spec g (a+h)).2.1 w v hn) hw hv
    subst w
    exact he.symm
  rcases le_total n m with h|h
  · exact common n m h i j hi hj
  · exact (common m n h j i hj hi).symm

def gradeSet (r : ℕ) : Set unitInterval :=
  ⋃ n : ℕ, ⋃ i : Fin ((g).d n), if i.val%N=r then (towerCell g n i).carrier else ∅

theorem mem_gradeSet (r : ℕ) (x : unitInterval) :
    x∈gradeSet N hN r ↔ ∃ (n : ℕ) (i : Fin ((g).d n)),i.val%N=r ∧ x∈(towerCell g n i).carrier := by
  unfold gradeSet
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨n,i,hi⟩
    by_cases h : i.val%N=r
    · exact ⟨n,i,h,by simpa [h] using hi⟩
    · simp [h] at hi
  · rintro ⟨n,i,he,hi⟩
    exact ⟨n,i,by simpa [he] using hi⟩

theorem gradeSet_measurable (r : ℕ) : MeasurableSet (gradeSet N hN r) := by
  unfold gradeSet
  apply MeasurableSet.iUnion
  intro n
  apply MeasurableSet.iUnion
  intro i
  split
  · exact cell_measurable g n i
  · exact MeasurableSet.empty

theorem gradeSet_unique (r s : ℕ) (x : unitInterval)
    (hr : x∈gradeSet N hN r) (hs : x∈gradeSet N hN s) : r=s := by
  obtain ⟨n,i,hir,hi⟩ := (mem_gradeSet N hN r x).mp hr
  obtain ⟨m,j,hjs,hj⟩ := (mem_gradeSet N hN s x).mp hs
  have h := intersecting_cells_grade N hN n m i j x hi hj
  change i.val%N=j.val%N at h
  exact hir.symm.trans (h.trans hjs)

/-- A total label with value zero on the measure-zero missing endpoint. -/
def stableLabel (x : unitInterval) : ℕ :=
  ∑ i : Fin N, (gradeSet N hN i.val).indicator (fun _ => i.val) x

theorem stableLabel_of_mem (r : ℕ) (hr : r< N) (x : unitInterval)
    (hx : x∈gradeSet N hN r) : stableLabel N hN x=r := by
  classical
  unfold stableLabel
  rw [Finset.sum_eq_single (⟨r,hr⟩ : Fin N)]
  · exact Set.indicator_of_mem hx _
  · intro j _ hj
    apply Set.indicator_of_notMem
    intro h
    apply hj
    apply Fin.ext
    exact gradeSet_unique N hN j.val r x h hx
  · simp

theorem stableLabel_cell (n : ℕ) (i : Fin ((g).d n)) (x : unitInterval)
    (hx : x∈(towerCell g n i).carrier) : stableLabel N hN x=i.val%N :=
  stableLabel_of_mem N hN _ (Nat.mod_lt _ hN) x ((mem_gradeSet N hN _ x).mpr ⟨n,i,rfl,hx⟩)

theorem stableLabel_lt (x : unitInterval) : stableLabel N hN x< N := by
  classical
  by_cases hx : ∃ r< N,x∈gradeSet N hN r
  · obtain ⟨r,hr,hm⟩ := hx
    rw [stableLabel_of_mem N hN r hr x hm]
    exact hr
  · have hz : stableLabel N hN x=0 := by
      unfold stableLabel
      apply Finset.sum_eq_zero
      intro i _
      exact Set.indicator_of_notMem (fun hm=> hx ⟨i.val,i.isLt,hm⟩) _
    simpa [hz] using hN

theorem stableLabel_measurable : Measurable (stableLabel N hN) := by
  unfold stableLabel
  exact Finset.measurable_sum _ (fun i _=> measurable_const.indicator (gradeSet_measurable N hN i.val))

theorem stableLabel_sector_measurable (d r : ℕ) : MeasurableSet (sector (stableLabel N hN) d r) := by
  unfold sector
  exact (measurableSet_singleton r).preimage ((measurable_of_countable (fun t : ℕ=> t%d)).comp (stableLabel_measurable N hN))

/-- All N residues already occur at level one. -/
theorem level_one_ge_period : N≤ (g).d 1 := by
  change N≤(stepGeometry N hN 0).dimension N
  unfold SeparatorData.dimension SeparatorData.offset
  omega

theorem cell_measure_pos (n : ℕ) (i : Fin ((g).d n)) : 0< lebesgue (towerCell g n i).carrier := by
  apply pos_iff_ne_zero.mpr
  intro hz
  have hv := cellWeight_measure g n i
  change (lebesgue (towerCell g n i).carrier).toReal=cellWeight g n i at hv
  rw [hz,ENNReal.toReal_zero] at hv
  exact (cellWeight_pos g n i).ne' hv.symm

theorem stableLabel_positive_measure (r : ℕ) (hr : r< N) :
    0< lebesgue {x | stableLabel N hN x=r} := by
  let i : Fin ((g).d 1) := ⟨r,hr.trans_le (level_one_ge_period N hN)⟩
  apply (cell_measure_pos N hN 1 i).trans_le
  apply measure_mono
  intro x hx
  exact (stableLabel_cell N hN 1 i x hx).trans (Nat.mod_eq_of_lt hr)

/-- Compatibility with coarser gcd residues, used for the sector test. -/
theorem stableLabel_cell_mod (d : ℕ) (hd : d∣N) (n : ℕ) (i : Fin ((g).d n))
    (x : unitInterval) (hx : x∈(towerCell g n i).carrier) :
    stableLabel N hN x%d=i.val%d := by
  rw [stableLabel_cell N hN n i x hx]
  exact Nat.mod_mod_of_dvd _ hd

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalCellStep.lean -/

/-! Specialization to the actual ungraded cell layout and the interface
between a normalized infinite coefficient sequence and its finite jets.
No power-series convergence is used to select a finite matrix. Uncompiled. -/
noncomputable section
open Polynomial
open scoped Matrix BigOperators ComplexOrder
namespace PositiveInvariantSubspace.LJW

local notation "g" => powerCellLayout 1 zero_lt_one

/-- Coefficient index j denotes degree j+1 throughout. -/
def NormalizedSeries (a : ℕ→ℂ) (k : ℕ) : Prop :=
  0< k ∧ a (k-1)=1 ∧ ∀ j,j+1< k→ a j=0

def formalJetArray (D k : ℕ) (a : ℕ→ℂ) : Fin D→ℂ := fun j=> a (k+j.val)

theorem formalHeadPoly_coeff_succ (a : ℕ→ℂ) (D j : ℕ) :
    (formalHeadPoly a D).coeff (j+1)=if j< D-1 then a j else 0 := by
  classical
  rw [formalHeadPoly,finsetSum_coeff]
  by_cases hj : j< D-1
  · rw [if_pos hj,Finset.sum_eq_single j]
    · simp [coeff_C_mul_X_pow]
    · intro i _ hi
      simp [coeff_C_mul_X_pow,hi,hi.symm]
    · simp [hj]
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro i hi
    have he : i≠j := by intro h; subst i; exact hj (Finset.mem_range.mp hi)
    simp [coeff_C_mul_X_pow,he,he.symm]

/-- Finite evaluation at a nilpotent equals the normalized jet exactly;
no truncation error is hidden in this identification. -/
theorem formalHeadPoly_jet (a : ℕ→ℂ) (k D : ℕ) (ha : NormalizedSeries a k) :
    JetEq D (X^k*normalizedJet (formalJetArray D k a)) (formalHeadPoly a D) := by
  obtain ⟨hk,hfirst,hzero⟩ := ha
  apply (jetEq_iff _ _ _).mpr
  intro j hj
  rw [coeff_X_pow_mul']
  cases j with
  | zero => rw [if_neg (by omega),formalHeadPoly_const]
  | succ j =>
    rw [formalHeadPoly_coeff_succ,if_pos (show j < D-1 by omega)]
    by_cases hkj : k≤ j+1
    · rw [if_pos hkj]
      by_cases he : j+1=k
      · rw [show j+1-k=0 by omega,normalizedJet_const,show j=k-1 by omega,hfirst]
      · have hr : j+1-k=(j-k)+1 := by omega
        rw [hr,normalizedJet_coeff,dif_pos (by omega)]
        change a (k+(j-k))=a j
        rw [show k+(j-k)=j by omega]
    · rw [if_neg hkj,hzero j (by omega)]

/-- An expanding envelope radius; it is known before choosing any finite
matrix. It handles even a sequence with zero ordinary analytic radius. -/
def formalCoeffCap (n : ℕ) : ℝ := (n:ℝ)+2

def formalJetRadius (B : ℕ→ℝ) (n D : ℕ) : ℝ :=
  formalCoeffCap n*(1+formalNextWeight B (D+stageK n))

theorem formalJetArray_bound (B : ℕ→ℝ) (hB : ∀ j,0≤ B j) (a : ℕ→ℂ) (n D k : ℕ)
    (hk : k≤ stageK n) (ha : ∀ j,‖a j‖≤ formalCoeffCap n*B j) :
    ‖formalJetArray D k a‖≤ formalJetRadius B n D := by
  have hc : 0≤ formalCoeffCap n := by unfold formalCoeffCap; positivity
  have hR : 0≤ formalJetRadius B n D := mul_nonneg hc (by
    linarith [formalNextWeight_nonneg B hB (D+stageK n)])
  apply (pi_norm_le_iff_of_nonneg hR).mpr
  intro i
  change ‖a (k+i.val)‖≤_
  exact (ha _).trans (mul_le_mul_of_nonneg_left
    ((formalNextWeight_term B hB (show k+i.val< D+stageK n by omega)).trans (by linarith)) hc)

/-- Actual cell finite formal step. The definition of the geometry is
identical to the already written N=1 graded-powers geometry. -/
theorem actual_cell_formal_step (n : ℕ) (t : RawMatrix g n)
    (ht : LowerWidth t 1) (pt : ∀ i j,0≤ t i j)
    (st : ∀ i j : Fin ((g).d n),i.val=j.val+1→0< t i j)
    (M δ γ a c V W J : ℝ) (hM : M<1) (htM : EndpointBound (cellWeight g n) t M)
    (hδ : 0<δ) (hγ : 0<γ) (ha : 0< a) (hc : 0< c) (hV : 0≤ V) (hW : 0≤ W) :
    let e := stepLeft 1 zero_lt_one n
    let f := stepRight 1 zero_lt_one n
    let w := cellWeight g (n+1)
    ∃ (S : RawMatrix g (n+1)) (M' μ : ℝ),M'<1 ∧ 0<μ ∧
      EndpointBound w S M' ∧ EndpointBound w (S-rawAlpha g n t) δ ∧
      (∀ i j,rawAlpha g n t i j≤ S i j) ∧ (∀ i j,0≤ S i j) ∧ LowerWidth S 1 ∧
      (∀ i j : Fin ((g).d (n+1)),i.val=j.val+1→0< S i j) ∧ S^((g).d (n+1))=0 ∧
      (∀ (k : ℕ) (x : Fin ((g).d (n+1)) → ℂ) (v u : Fin ((g).d (n+1)) → ℂ),‖x‖≤ J→ CopyPowerTest (K:=stageK n) 1 e f w a c V W k v u→
        ∃ Z : RawMatrix g (n+1),RawFormalBall w S (X^k*normalizedJet x) Z ∧ μ≤(rawPair w (Z *ᵥ v) u).re) ∧
      (∀ k,0< k→ k∣stageK n→∀ x : Fin ((g).d (n+1))→ℂ,‖x‖≤ J→∀ A B : RawMatrix g n,
        RawFormalBall (cellWeight g n) t (X^k*normalizedJet x) A→
        RawFormalBall (cellWeight g n) t (X^k*normalizedJet x) B→
        ∃ Z : RawMatrix g (n+1),RawFormalBall w S (X^k*normalizedJet x) Z ∧
          EndpointBound w (Z-(show RawMatrix g (n+1) from paddedMatrix e A+paddedMatrix f B)) γ) := by
  dsimp only
  let d := (powerDimSeq 1 zero_lt_one n).val
  let K := stageK n
  let m := towerCompanionSize 1 K d
  let e := stepLeft 1 zero_lt_one n
  let f := stepRight 1 zero_lt_one n
  let w := cellWeight g (n+1)
  have hd := (powerDimSeq 1 zero_lt_one n).property.1
  have hK := stageK_pos n
  obtain ⟨hm,hdm⟩ := towerCompanion_large 1 K d zero_lt_one hK
  obtain ⟨_,hmK⟩ := towerCompanion_mod 1 K d
  obtain ⟨ω,hω,hw⟩ := cellWeight_positive_floor g (n+1) (powerDimSeq 1 zero_lt_one (n+1)).property.1
  have hwL (i : Fin d) : w (e i)=cellWeight g n i/2 := by
    rw [←powerSlots_left 1 zero_lt_one n i]
    exact cellWeight_old g n i false
  have hwR (i : Fin d) : w (f i)=cellWeight g n i/2 := by
    rw [←powerSlots_right 1 zero_lt_one n i]
    exact cellWeight_old g n i true
  obtain ⟨S,M',μ,hM',hμ,hS,hSX,hDom,hpos,hL,hSub,hnil,hReach,hSplit⟩ :=
    actual_formal_step hd hm hdm hK hmK t ht pt st (cellWeight g n)
      M δ γ a c V W J hM htM hδ hγ ha hc hV hW w ω hω hw hwL hwR
  have hbase : twoCopyBase e ((stepGeometry 1 zero_lt_one n).newEmbedding 1 zero_lt_one)
      (show 0< m by omega) t=rawAlpha g n t := (rawAlpha_powerCorners 1 zero_lt_one n t).symm
  erw [hbase] at hSX hDom
  exact ⟨S,M',μ,hM',hμ,hS,hSX,hDom,hpos,hL,hSub,hnil,hReach,hSplit⟩

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: SectorMask.lean -/

/-! Actual multiplication by measurable-set indicators, bounded on every
exponent. These are closed linear support spaces, not merely order ideals. -/
noncomputable section
open MeasureTheory Classical Filter Polynomial
open scoped BigOperators ENNReal Topology
namespace PositiveInvariantSubspace.LJW

/-- Restrict an actual Lp element to a measurable set in the same Lp. -/
def maskVal (p : Exponent) (A : Set unitInterval) (hA : MeasurableSet A) (x : L p) : L p :=
  ((Lp.memLp x).indicator hA.nullMeasurableSet).toLp (A.indicator x)

theorem maskVal_ae (p : Exponent) (A : Set unitInterval) (hA : MeasurableSet A) (x : L p) :
    ⇑(maskVal p A hA x)=ᵐ[lebesgue] A.indicator x :=
  ((Lp.memLp x).indicator hA.nullMeasurableSet).coeFn_toLp

theorem maskVal_norm (p : Exponent) (A : Set unitInterval) (hA : MeasurableSet A) (x : L p) :
    ‖maskVal p A hA x‖≤‖x‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top x)
  rw [eLpNorm_congr_ae (maskVal_ae p A hA x)]
  exact eLpNorm_indicator_le _ hA.nullMeasurableSet

def maskLinear (p : Exponent) (A : Set unitInterval) (hA : MeasurableSet A) : L p→ₗ[ℂ]L p where
  toFun := maskVal p A hA
  map_add' x y := by
    apply Lp.ext
    filter_upwards [maskVal_ae p A hA (x+y),maskVal_ae p A hA x,maskVal_ae p A hA y,
      Lp.coeFn_add x y,Lp.coeFn_add (maskVal p A hA x) (maskVal p A hA y)] with z hxy hx hy ha hb
    rw [hxy,hb,Pi.add_apply,hx,hy]
    by_cases hz : z∈A
    · simp only [Set.indicator_of_mem hz,ha,Pi.add_apply]
    · simp only [Set.indicator_of_notMem hz,add_zero]
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [maskVal_ae p A hA (c • x),maskVal_ae p A hA x,Lp.coeFn_smul c x,
      Lp.coeFn_smul c (maskVal p A hA x)] with z hcx hx ha hb
    rw [RingHom.id_apply,hcx,hb,Pi.smul_apply,hx]
    by_cases hz : z∈A
    · simp only [Set.indicator_of_mem hz,ha,Pi.smul_apply]
    · simp only [Set.indicator_of_notMem hz,smul_zero]

def maskOp (p : Exponent) (A : Set unitInterval) (hA : MeasurableSet A) : Op ℂ (L p) :=
  (maskLinear p A hA).mkContinuous 1 (fun x=> by simpa [maskLinear] using maskVal_norm p A hA x)

theorem maskOp_ae (p : Exponent) (A : Set unitInterval) (hA : MeasurableSet A) (x : L p) :
    ⇑(maskOp p A hA x)=ᵐ[lebesgue] A.indicator x := maskVal_ae p A hA x

theorem maskOp_contract (p : Exponent) (A : Set unitInterval) (hA : MeasurableSet A) :
    ‖maskOp p A hA‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x=> by
      simpa [maskOp,maskLinear] using maskVal_norm p A hA x)

theorem maskOp_supported (p : Exponent) (A : Set unitInterval) (hA : MeasurableSet A) (x : L p) :
    SupportedOn p A (maskOp p A hA x) := by
  filter_upwards [maskOp_ae p A hA x] with y hy
  intro hyA
  rw [hy,Set.indicator_of_notMem hyA]

theorem supportedOn_iff_mask (p : Exponent) (A : Set unitInterval) (hA : MeasurableSet A) (x : L p) :
    SupportedOn p A x ↔ maskOp p A hA x=x := by
  constructor
  · intro hx
    apply Lp.ext
    filter_upwards [hx,maskOp_ae p A hA x] with z hz hm
    rw [hm]
    by_cases he : z∈A
    · exact Set.indicator_of_mem he _
    · rw [Set.indicator_of_notMem he,hz he]
  · intro h
    rw [←h]
    exact maskOp_supported p A hA x

theorem supportedOn_congr (p q : Exponent) (A : Set unitInterval) (x : L p) (y : L q)
    (he : ⇑x=ᵐ[lebesgue]⇑y) : SupportedOn p A x↔SupportedOn q A y := by
  constructor
  · intro hx
    filter_upwards [he,hx] with z hz hx
    intro h
    exact hz.symm.trans (hx h)
  · intro hy
    filter_upwards [he,hy] with z hz hy
    intro h
    exact hz.trans (hy h)

/-- The support space is closed since it is the fixed-point space of a
continuous projection; no support-convergence result is assumed. -/
theorem supportedOn_closed (p : Exponent) (A : Set unitInterval) (hA : MeasurableSet A) :
    IsClosed {x : L p | SupportedOn p A x} := by
  simp_rw [supportedOn_iff_mask p A hA]
  exact isClosed_eq (maskOp p A hA).continuous continuous_id

variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN

def gradeMask (d r n : ℕ) (v : RawVec g n) : RawVec g n :=
  fun i=> if i.val%d=r then v i else 0

/-- On every actual step, sector projection is exactly coordinate masking. -/
theorem maskOp_realize (p : Exponent) (d r n : ℕ) (hd : d∣N) (v : RawVec g n) :
    maskOp p (sector (stableLabel N hN) d r) (stableLabel_sector_measurable N hN d r) (rawRealize g p n v)=
      rawRealize g p n (gradeMask N hN d r n v) := by
  apply Lp.ext
  filter_upwards [maskOp_ae p _ (stableLabel_sector_measurable N hN d r) (rawRealize g p n v),
    rawRealize_values g p n v,rawRealize_values g p n (gradeMask N hN d r n v)] with x hx hv hm
  rw [hx]
  by_cases h : x∈⋃ i,(towerCell g n i).carrier
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    have he := stableLabel_cell_mod N hN d hd n i x hi
    rw [hm.1 i hi]
    by_cases hh : i.val%d=r
    · have hsec : x∈sector (stableLabel N hN) d r := he.trans hh
      rw [Set.indicator_of_mem hsec,hv.1 i hi]
      simp [gradeMask,hh]
    · have hsec : x∉sector (stableLabel N hN) d r := fun hsec=> hh (he.symm.trans hsec)
      rw [Set.indicator_of_notMem hsec]
      simp [gradeMask,hh]
  · rw [hm.2 h]
    by_cases hh : x∈sector (stableLabel N hN) d r
    · rw [Set.indicator_of_mem hh,hv.2 h]
    · rw [Set.indicator_of_notMem hh]

/-- A realized step supported on a sector has no nonzero coordinate in
another residue. Injectivity uses positive measure of every cell. -/
theorem realize_supported_coords (p : Exponent) (d r n : ℕ) (hd : d∣N) (v : RawVec g n)
    (hv : SupportedOn p (sector (stableLabel N hN) d r) (rawRealize g p n v)) :
    ∀ i,v i≠0→ Nat.ModEq d i.val r := by
  intro i hi
  have he := (supportedOn_iff_mask p _ (stableLabel_sector_measurable N hN d r) _).mp hv
  rw [maskOp_realize N hN p d r n hd] at he
  have hh := congrFun (rawLinear_injective g p n he) i
  have hrem : i.val%d=r := by
    by_contra hn
    have hz : gradeMask N hN d r n v i=0 := by simp [gradeMask,hn]
    rw [hz] at hh
    exact hi hh.symm
  change i.val%d=r%d
  rw [←hrem,Nat.mod_mod]

/-- `rawCoarsen` preserves the stable label of the parent; both children
have that same label. -/
theorem rawCoarsen_gradeMask (d r n : ℕ) (hd : d∣N) (v : RawVec g (n+1)) :
    rawCoarsen g n (gradeMask N hN d r (n+1) v)=
      gradeMask N hN d r n (rawCoarsen g n v) := by
  funext i
  have hf : ((g).slots n (.inl (i,false))).val%d=i.val%d := (powerSlot_grade N hN n i false).of_dvd hd
  have ht : ((g).slots n (.inl (i,true))).val%d=i.val%d := (powerSlot_grade N hN n i true).of_dvd hd
  unfold rawCoarsen gradeMask
  rw [hf,ht]
  split <;> simp_all

theorem rawDown_gradeMask (d r n h : ℕ) (hd : d∣N) (v : RawVec g (n+h)) :
    rawDown g n h (gradeMask N hN d r (n+h) v)=gradeMask N hN d r n (rawDown g n h v) := by
  induction h with
  | zero=> rfl
  | succ h ih=>
    change rawDown g n h (rawCoarsen g (n+h) (gradeMask N hN d r (n+h+1) v))=
      gradeMask N hN d r n (rawDown g n h (rawCoarsen g (n+h) v))
    rw [rawCoarsen_gradeMask N hN d r (n+h) hd,ih]

/-- The actual conditional averaging projection commutes with the sector
projection, proved on the dense tail and extended by continuity. -/
theorem rawProjection_gradeMask (p : Exponent) (hp : p.val≠⊤) (d r n : ℕ) (hd : d∣N) (x : L p) :
    let M:=maskOp p (sector (stableLabel N hN) d r) (stableLabel_sector_measurable N hN d r)
    rawProjection g p hp n (M x)=M (rawProjection g p hp n x) := by
  dsimp only
  let M:=maskOp p (sector (stableLabel N hN) d r) (stableLabel_sector_measurable N hN d r)
  change rawProjection g p hp n (M x)=M (rawProjection g p hp n x)
  apply (rawTail_dense g p hp n).induction (P:=fun y=> rawProjection g p hp n (M y)=M (rawProjection g p hp n y)) _
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro y hy
  obtain ⟨h,v,rfl⟩ := Set.mem_iUnion.mp hy
  dsimp only [M]
  rw [maskOp_realize N hN p d r (n+h) hd,(rawProjection_spec g p hp n).1 h,
    (rawProjection_spec g p hp n).1 h,maskOp_realize N hN p d r n hd,rawDown_gradeMask N hN d r n h hd]

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalTowerRecursion.lean -/

/-! Concrete envelope-dependent formal-series tower. The dimensions are those
of the already constructed N=1 cell geometry, fixed before any tolerances.
All source in this module is a proof-body draft, not kernel-checked. -/
noncomputable section
open Polynomial Filter
open scoped Matrix BigOperators ComplexOrder Topology
namespace PositiveInvariantSubspace.LJW

local notation "g" => powerCellLayout 1 zero_lt_one

/-- The geometry grows independently of the selected matrices. -/
theorem formalDim_succ (n : ℕ) : (g).d n < (g).d (n+1) := by
  have h := stageGeometry_grows 1 (stageK n) zero_lt_one (stageK_pos n) (powerDimSeq 1 zero_lt_one n)
  change 2*(g).d n < (g).d (n+1) at h
  omega

theorem formalDim_ge (n : ℕ) : n+1 ≤ (g).d n := by
  induction n with
  | zero => rw [(g).d_zero]
  | succ n ih => have h := formalDim_succ n; omega

theorem formalHead_congr (a : ℕ→ℂ) {d D : ℕ} (hdD : d≤ D) :
    JetEq d (formalHeadPoly a D) (formalHeadPoly a d) := by
  apply (jetEq_iff _ _ _).mpr
  intro j hj
  cases j with
  | zero => simp only [formalHeadPoly_const]
  | succ j => rw [formalHeadPoly_coeff_succ,formalHeadPoly_coeff_succ,
      if_pos (by omega),if_pos (by omega)]

theorem formalHead_eval_jet {d D k : ℕ} (a : ℕ→ℂ) (ha : NormalizedSeries a k)
    (hdD : d≤ D) (t : SquareMatrix d) (ht : t^d=0) :
    aeval t (X^k*normalizedJet (formalJetArray D k a)) = aeval t (formalHeadPoly a d) :=
  (((formalHeadPoly_jet a k D ha).weaken hdD).trans (formalHead_congr a hdD)).eval t ht

/-- Norm radius for both the limiting normalized evaluation and the finite
head: 1 + cap*(1+the finite coefficient mass) is deliberately generous. -/
def formalOpRadius (B : ℕ→ℝ) (n : ℕ) : ℝ :=
  1+formalCoeffCap n*(1+formalNextWeight B ((g).d n))

theorem formalCoeffCap_pos (n : ℕ) : 0< formalCoeffCap n := by unfold formalCoeffCap; positivity

theorem formalOpRadius_ge_one (B : ℕ→ℝ) (hB : ∀ j,0≤ B j) (n : ℕ) :
    1≤ formalOpRadius B n := by
  unfold formalOpRadius
  have h := formalNextWeight_nonneg B hB ((g).d n)
  have h' := mul_nonneg (formalCoeffCap_pos n).le (show 0≤1+formalNextWeight B ((g).d n) by linarith)
  linarith

/-- Polynomial sensitivity for evaluations which need not be contractions.
Use R^i rather than R^(i-1), so the zero degree causes no special case. -/
def formalPolyCost (R : ℝ) (q : ℂ[X]) : ℝ :=
  ∑ i ∈ q.support, ‖q.coeff i‖*((i:ℝ)*R^i)

theorem formalPolyCost_nonneg {R : ℝ} (hR : 0≤ R) (q : ℂ[X]) : 0≤ formalPolyCost R q := by
  unfold formalPolyCost
  exact Finset.sum_nonneg (fun i _=> by positivity)

theorem formalPolyCost_bound (R : ℝ) (hR : 1≤ R) (d : ℕ) (q : ℂ[X])
    (hq : ∀ i : ℕ,d≤ i→ q.coeff i=0) :
    formalPolyCost R q ≤ (d:ℝ)*R^d*coeffL1 (fun i : Fin d=> q.coeff i.val) := by
  classical
  have hsub : q.support ⊆ Finset.range d := by
    intro i hi
    exact Finset.mem_range.mpr (lt_of_not_ge (fun h=> mem_support_iff.mp hi (hq i h)))
  unfold formalPolyCost
  calc
    _ ≤ ∑ i ∈ Finset.range d,‖q.coeff i‖*((i:ℝ)*R^i) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _=> by positivity)
    _ ≤ ∑ i ∈ Finset.range d,((d:ℝ)*R^d)*‖q.coeff i‖ := by
      apply Finset.sum_le_sum
      intro i hi
      have hid := (Finset.mem_range.mp hi).le
      have hpow : R^i≤ R^d := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hid
        rw [pow_add]
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR)
      have hmul := mul_le_mul (show (i:ℝ)≤ d by exact_mod_cast hid) hpow (by positivity) (by positivity)
      simpa only [mul_comm ‖q.coeff i‖] using mul_le_mul_of_nonneg_left hmul (norm_nonneg (q.coeff i))
    _ = _ := by rw [←Finset.mul_sum,coeffL1,Fin.sum_univ_eq_sum_range (fun i => ‖q.coeff i‖)]

/-- Uniform representatives for the actual finite head. The only compact
parameter family is the finite jet; the infinite series is not assumed
analytic. The upper bound on the leading order is finite at each stage. -/
theorem formalNode_rep_exists (B : ℕ→ℝ) (hB : ∀ j,0≤ B j) (n : ℕ)
    (t : RawMatrix g n) (ht : LowerWidth t 1)
    (hs : ∀ i j : Fin ((g).d n),i.val=j.val+1→0< t i j) :
    ∃ C : ℝ,0< C ∧ ∀ k,0< k→ k≤ n+1→∀ a : ℕ→ℂ,
      NormalizedSeries a k→(∀ j,‖a j‖≤ formalCoeffCap n*B j)→
      ∀ A : RawMatrix g n,RawFormalBall (cellWeight g n) t (formalHeadPoly a ((g).d n)) A→
      ∃ q : ℂ[X],X^2∣q ∧ aeval (aeval t (formalHeadPoly a ((g).d n))) q=A ∧
        formalPolyCost (formalOpRadius B n) q≤ C := by
  let d := (g).d n
  let J := formalJetRadius B n d
  let P := fun k M=>∀ a : ℕ→ℂ,NormalizedSeries a k→
    (∀ j,‖a j‖≤ formalCoeffCap n*B j)→∀ A : RawMatrix g n,
    RawFormalBall (cellWeight g n) t (formalHeadPoly a d) A→
    ∃ q : ℂ[X],X^2∣q ∧ aeval (aeval t (formalHeadPoly a d)) q=A ∧
      formalPolyCost (formalOpRadius B n) q≤ M
  let K := (Finset.range (n+2)).filter (fun k=>0< k)
  have hall : ∀ k∈K,∃ M : ℝ,0< M ∧ ∀ C,M≤ C→ P k C := by
    intro k hk
    have hk0 : 0< k := (Finset.mem_filter.mp hk).2
    have hkn : k≤ n+1 := by have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega
    have hkK : k≤ stageK n := Nat.le_of_dvd (stageK_pos n) (stageK_dvd_of_le k n hk0 hkn)
    obtain ⟨L,hL,hrep⟩ := rawFormalRep_uniform (D:=d) (powerDimSeq 1 zero_lt_one n).property.1
      hk0 t ht (fun i j h=>(hs i j h).ne') J
    let R := formalOpRadius B n
    have hR : 1≤ R := formalOpRadius_ge_one B hB n
    refine ⟨1+(d:ℝ)*R^d*L,by positivity,?_⟩
    intro C hC a ha hcap A hA
    let x := formalJetArray d k a
    have hx : ‖x‖≤ J := formalJetArray_bound B hB a n d k hkK hcap
    have he := formalHead_eval_jet a ha (le_refl d) t (rawLower_nilpotent t ht)
    have hA' : RawFormalBall (cellWeight g n) t (X^k*normalizedJet x) A := by
      unfold RawFormalBall at hA ⊢
      rwa [he]
    obtain ⟨q,hq,hqe,hcut,hmass⟩ := hrep (cellWeight g n) x hx A hA'
    refine ⟨q,hq,by rw [←he]; exact hqe,?_⟩
    calc
      _ ≤ (d:ℝ)*R^d*coeffL1 (fun j : Fin d=> q.coeff j.val) := formalPolyCost_bound R hR d q hcut
      _ ≤ (d:ℝ)*R^d*L := mul_le_mul_of_nonneg_left hmass (by positivity)
      _ ≤ C := by linarith
  obtain ⟨C,hC,hall'⟩ := finite_common_upper K P hall
  exact ⟨C,hC,fun k hk hkn=> hall' C le_rfl k (by simp [K,show k< n+2 by omega,hk])⟩

variable (B : ℕ→ℝ)

/-- Stage data selected from actual finite matrices. m is a decreasing
positive accumulator for all earlier series-tail requests. -/
structure FormalNode (n : ℕ) where
  t : RawMatrix g n
  M : ℝ
  delta : ℝ
  mu : ℝ
  margin : ℝ
  cost : ℝ
  m : ℝ
  strict : M<1
  bound : EndpointBound (cellWeight g n) t M
  lower : LowerWidth t 1
  positive : ∀ i j,0≤ t i j
  subdiag : ∀ i j : Fin ((g).d n),i.val=j.val+1→0< t i j
  delta_pos : 0< delta
  mu_pos : 0< mu
  margin_pos : 0< margin
  margin_le_mu : margin≤ mu
  cost_pos : 0< cost
  m_pos : 0< m
  m_le_one : m≤1
  m_error : formalCoeffCap n*m≤ dyadic (n+4)*margin/(cost+1)
  rep : ∀ k,0< k→ k≤ n+1→∀ a : ℕ→ℂ,NormalizedSeries a k→
    (∀ j,‖a j‖≤ formalCoeffCap n*B j)→∀ A : RawMatrix g n,
    RawFormalBall (cellWeight g n) t (formalHeadPoly a ((g).d n)) A→
    ∃ q : ℂ[X],X^2∣q ∧ aeval (aeval t (formalHeadPoly a ((g).d n))) q=A ∧
      formalPolyCost (formalOpRadius B n) q≤ cost

variable (hB : ∀ j,1≤ B j)

include hB in
private theorem formalNode_make {n : ℕ} (t : RawMatrix g n)
    (M δ μ r u : ℝ) (hM : M<1) (hb : EndpointBound (cellWeight g n) t M)
    (hl : LowerWidth t 1) (hp : ∀ i j,0≤ t i j)
    (hs : ∀ i j : Fin ((g).d n),i.val=j.val+1→0< t i j)
    (hδ : 0<δ) (hμ : 0<μ) (hr : 0< r) (hrμ : r≤μ) (hu : 0< u) :
    ∃ a : FormalNode B n, a.t=t ∧ a.M=M ∧ a.delta=δ ∧ a.mu=μ ∧ a.margin=r ∧ a.m≤ u := by
  obtain ⟨C,hC,hrep⟩ := formalNode_rep_exists B (fun j=>(zero_le_one.trans (hB j))) n t hl hs
  let e := dyadic (n+4)*r/(C+1)
  let m := min u (min 1 (e/(formalCoeffCap n+1)))
  have he : 0< e := div_pos (mul_pos (formalDyadic_pos _) hr) (by positivity)
  have hm : 0< m := lt_min hu (lt_min zero_lt_one (div_pos he (by have := formalCoeffCap_pos n; positivity)))
  have hm1 : m≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hme : m≤ e/(formalCoeffCap n+1) := (min_le_right _ _).trans (min_le_right _ _)
  have hh := (le_div_iff₀ (show 0< formalCoeffCap n+1 by have := formalCoeffCap_pos n; positivity)).mp hme
  have hmerror : formalCoeffCap n*m≤ e := by nlinarith [hm.le]
  exact ⟨⟨t,M,δ,μ,r,C,m,hM,hb,hl,hp,hs,hδ,hμ,hr,hrμ,hC,hm,hm1,hmerror,hrep⟩,
    rfl,rfl,rfl,rfl,rfl,min_le_left _ _⟩

include hB in
theorem formalFirst_exists : ∃ a : FormalNode B 0,
    a.t=0 ∧ a.delta=1/2 ∧ a.mu=1 ∧ a.margin=1 := by
  let t : RawMatrix g 0 := 0
  have hl : LowerWidth t 1 := fun _ _ _=> rfl
  have hs : ∀ i j : Fin ((g).d 0),i.val=j.val+1→0< t i j := by
    intro i j hij
    have hi := i.isLt
    change i.val < 1 at hi
    omega
  obtain ⟨a,ht,_,hd,hm,hr,_⟩ := formalNode_make B hB t 0 (1/2) 1 1 1 zero_lt_one
    (endpoint_zero _ 0 le_rfl (fun i=>(cellWeight_pos g 0 i).le)) hl (fun _ _=> le_rfl) hs
    (by norm_num) zero_lt_one zero_lt_one le_rfl zero_lt_one
  exact ⟨a,ht,hd,hm,hr⟩

def formalGamma {n : ℕ} (a : FormalNode B n) : ℝ := dyadic (n+4)*a.margin

def formalError {n : ℕ} (a : FormalNode B n) : ℝ := formalGamma B a/(a.cost+1)

def formalDeltaCap {n : ℕ} (a : FormalNode B n) : ℝ :=
  min (a.delta/2) (dyadic ((n+1)*(g).d n)/(2*((g).d n:ℝ)))

def formalDelta {n : ℕ} (a : FormalNode B n) : ℝ :=
  formalExtraDelta (formalDeltaCap B a) (formalError B a) a.m
    (formalHeadWeight B ((g).d n)) (formalNextWeight B ((g).d (n+1))) ((g).d n:ℝ)
    (formalCoeffCap n) ((g).d (n+1))

theorem formalGamma_pos {n : ℕ} (a : FormalNode B n) : 0< formalGamma B a :=
  mul_pos (formalDyadic_pos _) a.margin_pos

theorem formalError_pos {n : ℕ} (a : FormalNode B n) : 0< formalError B a :=
  div_pos (formalGamma_pos B a) (by have := a.cost_pos; positivity)

include hB in
theorem formalDelta_spec {n : ℕ} (a : FormalNode B n) :
    0< formalDelta B a ∧ formalDelta B a≤ a.delta/2 ∧
    2*((g).d n:ℝ)*formalDelta B a≤ dyadic ((n+1)*(g).d n) ∧
    2*formalCoeffCap n*formalHeadWeight B ((g).d n)*formalDelta B a≤ formalError B a/2 ∧
    2*((g).d n:ℝ)*formalNextWeight B ((g).d (n+1))*formalDelta B a≤ a.m*dyadic ((g).d (n+1)+3) := by
  have hd : 0<((g).d n:ℝ) := by exact_mod_cast (powerDimSeq 1 zero_lt_one n).property.1
  have hc : 0< formalDeltaCap B a := lt_min (half_pos a.delta_pos)
    (div_pos (formalDyadic_pos _) (by positivity))
  have he := formalExtraDelta_spec (formalDeltaCap B a) (formalError B a) a.m
    (formalHeadWeight B ((g).d n)) (formalNextWeight B ((g).d (n+1))) ((g).d n:ℝ)
    (formalCoeffCap n) ((g).d (n+1)) hc (formalError_pos B a) a.m_pos
    (formalHeadWeight_nonneg B (fun j=> zero_le_one.trans (hB j)) _) 
    (formalNextWeight_nonneg B (fun j=> zero_le_one.trans (hB j)) _) hd.le (formalCoeffCap_pos n).le
  change 0< formalDelta B a ∧ formalDelta B a≤ formalDeltaCap B a ∧ _ at he
  have hs := (le_div_iff₀ (show 0<2*((g).d n:ℝ) by positivity)).mp
    (he.2.1.trans (min_le_right _ _))
  exact ⟨he.1,he.2.1.trans (min_le_left _ _),by nlinarith only [hs],he.2.2.1,he.2.2.2⟩

/-- The actual whole-space Reach and Split, stated using the same normalized
infinite sequence at both adjacent levels, but evaluated only by finite heads. -/
structure FormalFollows {n : ℕ} (a : FormalNode B n) (b : FormalNode B (n+1)) : Prop where
  delta_eq : b.delta=formalDelta B a
  margin_eq : b.margin=min b.mu a.margin
  m_le : b.m≤ a.m
  close : EndpointBound (cellWeight g (n+1)) (b.t-rawAlpha g n a.t) b.delta
  dominate : ∀ i j,rawAlpha g n a.t i j≤ b.t i j
  reach : ∀ k (f : ℕ→ℂ),NormalizedSeries f k→(∀ j,‖f j‖≤ formalCoeffCap n*B j)→∀ v u,
    CopyPowerTest (K:=stageK n) 1 (stepLeft 1 zero_lt_one n) (stepRight 1 zero_lt_one n)
      (cellWeight g (n+1)) (nodeTestLower n) (nodeTestLower n) (nodeTestUpper n) (nodeTestUpper n) k v u→
    ∃ A : RawMatrix g (n+1),RawFormalBall (cellWeight g (n+1)) b.t (formalHeadPoly f ((g).d (n+1))) A ∧
      b.mu≤(rawPair (cellWeight g (n+1)) (A *ᵥ v) u).re
  split : ∀ k,0< k→ k∣stageK n→∀ f : ℕ→ℂ,NormalizedSeries f k→(∀ j,‖f j‖≤ formalCoeffCap n*B j)→
    ∀ A C : RawMatrix g n,
    RawFormalBall (cellWeight g n) a.t (formalHeadPoly f ((g).d n)) A→
    RawFormalBall (cellWeight g n) a.t (formalHeadPoly f ((g).d n)) C→
    ∃ Z : RawMatrix g (n+1),RawFormalBall (cellWeight g (n+1)) b.t (formalHeadPoly f ((g).d (n+1))) Z ∧
      EndpointBound (cellWeight g (n+1)) (Z-(show RawMatrix g (n+1) from paddedMatrix (stepLeft 1 zero_lt_one n) A+
        paddedMatrix (stepRight 1 zero_lt_one n) C)) (formalGamma B a)

include hB in
theorem formalSuccessor_exists {n : ℕ} (a : FormalNode B n) :
    ∃ b : FormalNode B (n+1), FormalFollows B a b := by
  let D := (g).d (n+1)
  let J := formalJetRadius B n D
  obtain ⟨S,M,μ,hM,hμ,hS,hclose,hdom,hpos,hl,hs,hnil,hReach,hSplit⟩ :=
    actual_cell_formal_step n a.t a.lower a.positive a.subdiag a.M (formalDelta B a)
      (formalGamma B a) (nodeTestLower n) (nodeTestLower n) (nodeTestUpper n) (nodeTestUpper n) J
      a.strict a.bound (formalDelta_spec B hB a).1 (formalGamma_pos B a)
      (nodeTestLower_pos n) (nodeTestLower_pos n) (nodeTestUpper_nonneg n) (nodeTestUpper_nonneg n)
  obtain ⟨b,ht,_,hδ,hm,hr,hmle⟩ := formalNode_make B hB S M (formalDelta B a) μ (min μ a.margin) a.m
    hM hS hl hpos hs (formalDelta_spec B hB a).1 hμ (lt_min hμ a.margin_pos) (min_le_left _ _) a.m_pos
  refine ⟨b,⟨hδ,by rw [hr,hm],hmle,?_,?_,?_,?_⟩⟩
  · rwa [ht,hδ]
  · rwa [ht]
  · intro k f hf hcap v u htest
    let x := formalJetArray D k f
    have hx : ‖x‖≤ J := formalJetArray_bound B (fun j=> zero_le_one.trans (hB j)) f n D k
      (Nat.le_of_dvd (stageK_pos n) htest.2.1) hcap
    obtain ⟨Z,hZ,hpair⟩ := hReach k x v u hx htest
    have he := formalHead_eval_jet f hf (le_refl D) S hnil
    rw [ht,hm]
    refine ⟨Z,?_,hpair⟩
    unfold RawFormalBall at hZ ⊢
    rwa [he] at hZ
  · intro k hk hkK f hf hcap A C hA hC
    let x := formalJetArray D k f
    have hx : ‖x‖≤ J := formalJetArray_bound B (fun j=> zero_le_one.trans (hB j)) f n D k
      (Nat.le_of_dvd (stageK_pos n) hkK) hcap
    have heold := formalHead_eval_jet f hf (formalDim_succ n).le a.t (rawLower_nilpotent a.t a.lower)
    have henew := formalHead_eval_jet f hf (le_refl D) S hnil
    have hA' : RawFormalBall (cellWeight g n) a.t (X^k*normalizedJet x) A := by
      unfold RawFormalBall at hA ⊢; rwa [heold]
    have hC' : RawFormalBall (cellWeight g n) a.t (X^k*normalizedJet x) C := by
      unfold RawFormalBall at hC ⊢; rwa [heold]
    obtain ⟨Z,hZ,herr⟩ := hSplit k hk hkK x hx A C hA' hC'
    rw [ht]
    refine ⟨Z,?_,herr⟩
    unfold RawFormalBall at hZ ⊢; rwa [henew] at hZ

/-- The actual matrices are chosen recursively, using only known data. -/
def formalNodes : (n : ℕ) → FormalNode B n
  | 0 => (formalFirst_exists B hB).choose
  | n+1 => (formalSuccessor_exists B hB (formalNodes n)).choose

local notation "s" => formalNodes B hB

theorem formalNodes_initial : (s 0).t=0 ∧ (s 0).delta=1/2 ∧ (s 0).mu=1 ∧ (s 0).margin=1 :=
  (formalFirst_exists B hB).choose_spec

theorem formalNodes_follows (n : ℕ) : FormalFollows B (s n) (s (n+1)) :=
  (formalSuccessor_exists B hB (s n)).choose_spec

theorem formalNodes_budget (n : ℕ) :
    (s (n+1)).delta≤(s n).delta/2 ∧
    2*((g).d n:ℝ)*(s (n+1)).delta≤ dyadic ((n+1)*(g).d n) ∧
    2*formalCoeffCap n*formalHeadWeight B ((g).d n)*(s (n+1)).delta≤ formalError B (s n)/2 ∧
    2*((g).d n:ℝ)*formalNextWeight B ((g).d (n+1))*(s (n+1)).delta≤(s n).m*dyadic ((g).d (n+1)+3) := by
  rw [(formalNodes_follows B hB n).delta_eq]
  exact (formalDelta_spec B hB _).2

theorem formalNodes_m_antitone : Antitone (fun n=>(s n).m) :=
  antitone_nat_of_succ_le (fun n=>(formalNodes_follows B hB n).m_le)

theorem formalNodes_margin_le {n l : ℕ} (h : n≤ l) : (s l).margin≤(s n).mu := by
  have hm : Antitone (fun j=>(s j).margin) :=
    antitone_nat_of_succ_le (fun j=> by rw [(formalNodes_follows B hB j).margin_eq]; exact min_le_right _ _)
  exact (hm h).trans (s n).margin_le_mu

theorem formalNodes_delta_decay (n k : ℕ) : (s (n+k)).delta≤(s n).delta*dyadic k := by
  induction k with
  | zero=> simp [dyadic]
  | succ k ih=>
    calc
      _ ≤ (s (n+k)).delta/2 := (formalNodes_budget B hB (n+k)).1
      _ ≤ ((s n).delta*dyadic k)/2 := by linarith
      _ = _ := by simp [dyadic,pow_succ]; ring

/-- Monotonicity of the expanding coefficient class. -/
theorem formalCap_mono {n l : ℕ} (h : n≤ l) : formalCoeffCap n≤ formalCoeffCap l := by
  unfold formalCoeffCap
  exact add_le_add_left (Nat.cast_le.mpr h) _

include hB in
theorem formalCap_bound_later (a : ℕ→ℂ) {n l : ℕ} (h : n≤ l)
    (ha : ∀ j,‖a j‖≤ formalCoeffCap n*B j) : ∀ j,‖a j‖≤ formalCoeffCap l*B j :=
  fun j=>(ha j).trans (mul_le_mul_of_nonneg_right (formalCap_mono h) (zero_le_one.trans (hB j)))

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: SectorPowers.lean -/

/-! Support preservation and the ordinary sector cyclicity theorem for the
concrete forward and adjoint limits on all finite Lebesgue Lp spaces. -/
noncomputable section
open MeasureTheory Classical Filter Polynomial
open scoped BigOperators ENNReal Topology Matrix
namespace PositiveInvariantSubspace.LJW

section FiniteGrade
variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN
local notation "s" => powerNodes N hN

theorem rawAdjoint_graded (n : ℕ) (A : RawMatrix g n) (hA : GradedWidth A N 1) :
    GradedWidth (rawAdjoint (cellWeight g n) A) N (N-1) := by
  intro i j hn
  have ha : A j i≠0 := fun hz=> hn (by simp [rawAdjoint,hz])
  have hh := (hA j i ha).add_right (N-1)
  have he : i.val+1+(N-1)=i.val+N := by omega
  rw [he] at hh
  have hz : Nat.ModEq N (i.val+N) i.val := by simp [Nat.ModEq,Nat.add_mod]
  exact (hh.trans hz).symm

theorem rawAlpha_graded (n q : ℕ) (A : RawMatrix g n) (hA : GradedWidth A N q) :
    GradedWidth (rawAlpha g n A) N q := by
  intro i j hn
  obtain ⟨i,rfl⟩ := ((g).slots n).surjective i
  obtain ⟨j,rfl⟩ := ((g).slots n).surjective j
  rw [rawAlpha_slots] at hn
  rcases i with ⟨i,b⟩ | i <;> rcases j with ⟨j,c⟩ | j
  · by_cases he : b=c
    · subst c
      have h := hA i j (by simpa [duplicateMatrix] using hn)
      exact (powerSlot_grade N hN n i b).trans (h.trans ((powerSlot_grade N hN n j b).add_right q).symm)
    · simp [duplicateMatrix,he] at hn
  · simp [duplicateMatrix] at hn
  · simp [duplicateMatrix] at hn
  · simp [duplicateMatrix] at hn

theorem rawIter_graded (n q h : ℕ) (A : RawMatrix g n) (hA : GradedWidth A N q) :
    GradedWidth (rawIter g n A h) N q := by
  induction h with
  | zero=> exact hA
  | succ h ih=> exact rawAlpha_graded N hN (n+h) q _ ih

def directionGrade (N : ℕ) (b : Bool) : ℕ := if b then N-1 else 1

theorem powerStage_graded (b : Bool) (n : ℕ) :
    GradedWidth (powerStageMatrix N hN b n) N (directionGrade N b) := by
  cases b
  · exact (s n).graded
  · exact rawAdjoint_graded N hN n _ (s n).graded

/-- The exact finite shift identity for a matrix acting on a masked input. -/
theorem graded_mulVec_mask (n d r q : ℕ) (hd : d∣N) (A : RawMatrix g n)
    (hA : GradedWidth A N q) (v : RawVec g n) :
    gradeMask N hN d ((r+q)%d) n (A *ᵥ gradeMask N hN d r n v)=
      A *ᵥ gradeMask N hN d r n v := by
  classical
  funext i
  by_cases hi : i.val%d=(r+q)%d
  · simp [gradeMask,hi]
  · have hz : (A *ᵥ gradeMask N hN d r n v) i=0 := by
      rw [Matrix.mulVec_apply_eq_sum]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j.val%d=r
      · by_cases ha : A i j=0
        · simp [ha]
        · have hm : Nat.ModEq d i.val (j.val+q) := (hA i j ha).of_dvd hd
          change i.val%d=(j.val+q)%d at hm
          have hmod : (j.val+q)%d=(r+q)%d := by
            rw [Nat.add_mod j.val q d,hj]
            have hr : r%d=r := by rw [←hj,Nat.mod_mod]
            symm
            rw [Nat.add_mod r q d,hr]
          exact False.elim (hi (hm.trans hmod))
      · simp [gradeMask,hj]
    simp [gradeMask,hi,hz]

/-- Shift support on the actual infinite repeated-copy lift. -/
theorem rawHat_grade_shift (p : Exponent) (hp : p.val≠⊤) (n d r q : ℕ) (hd : d∣N)
    (A : RawMatrix g n) (hA : GradedWidth A N q) (x : L p)
    (hx : SupportedOn p (sector (stableLabel N hN) d r) x) :
    SupportedOn p (sector (stableLabel N hN) d ((r+q)%d)) (rawHat g p hp n A x) := by
  let U:=maskOp p (sector (stableLabel N hN) d r) (stableLabel_sector_measurable N hN d r)
  let V:=maskOp p (sector (stableLabel N hN) d ((r+q)%d)) (stableLabel_sector_measurable N hN d ((r+q)%d))
  have he : U x=x := (supportedOn_iff_mask p _ _ _).mp hx
  apply (supportedOn_iff_mask p _ _ _).mpr
  change V (rawHat g p hp n A x)=rawHat g p hp n A x
  rw [←he]
  apply (rawTail_dense g p hp n).induction
    (P:=fun y=> V (rawHat g p hp n A (U y))=rawHat g p hp n A (U y)) _
    (isClosed_eq (by fun_prop) (by fun_prop))
  intro y hy
  obtain ⟨h,v,rfl⟩ := Set.mem_iUnion.mp hy
  dsimp only [U,V]
  rw [maskOp_realize N hN p d r (n+h) hd,rawHat_spec g p hp n A h,
    maskOp_realize N hN p d ((r+q)%d) (n+h) hd]
  rw [graded_mulVec_mask N hN (n+h) d r q hd _ (rawIter_graded N hN n q h A hA) v]

/-- Norm convergence preserves the actual closed support space. -/
theorem powerLimit_grade_shift (p : Exponent) (hp : p.val≠⊤) (b : Bool) (d r : ℕ) (hd : d∣N)
    (x : L p) (hx : SupportedOn p (sector (stableLabel N hN) d r) x) :
    SupportedOn p (sector (stableLabel N hN) d ((r+directionGrade N b)%d))
      (powerLimit N hN p hp b x) := by
  let A:=sector (stableLabel N hN) d ((r+directionGrade N b)%d)
  have ht : Tendsto (fun n=> powerStageOp N hN p hp b n x) atTop (𝓝 (powerLimit N hN p hp b x)) :=
    (ContinuousLinearMap.apply ℂ (L p) x).continuous.continuousAt.tendsto.comp (powerLimit_tendsto N hN p hp b)
  apply (supportedOn_closed p A (stableLabel_sector_measurable N hN d _)).mem_of_tendsto ht
  filter_upwards [] with n
  exact rawHat_grade_shift N hN p hp n d r (directionGrade N b) hd _ (powerStage_graded N hN b n) x hx

/-- If d divides the power, the d-residue space is invariant. -/
theorem powerLimit_sector_invariant (p : Exponent) (hp : p.val≠⊤) (b : Bool) (d r k : ℕ)
    (hd : d∣N) (hdk : d∣k) (hr : r< d) (x : L p)
    (hx : SupportedOn p (sector (stableLabel N hN) d r) x) :
    SupportedOn p (sector (stableLabel N hN) d r) (((powerLimit N hN p hp b)^k) x) := by
  let q:=directionGrade N b
  have aux (m : ℕ) : SupportedOn p (sector (stableLabel N hN) d ((r+m*q)%d))
      (((powerLimit N hN p hp b)^m) x) := by
    induction m with
    | zero=> simpa [Nat.mod_eq_of_lt hr] using hx
    | succ m ih=>
      rw [pow_succ',ContinuousLinearMap.mul_apply]
      have h := powerLimit_grade_shift N hN p hp b d ((r+m*q)%d) hd _ ih
      convert h using 1
      congr 1
      rw [Nat.succ_mul,←Nat.add_assoc]
      simp only [Nat.mod_add_mod]
      rfl
  have he : (r+k*q)%d=r := by
    have hz : (k*q)%d=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdk q)
    rw [Nat.add_mod,hz,add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hr]
  simpa only [he] using aux k

end FiniteGrade

section SectorSeparation
variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN

/-- A functional restricted to a sector vanishes on every raw indicator
outside that sector. Projection of the input preserves its support. These
are the actual two coordinate hypotheses in firstHit_*_window. -/
theorem sector_grade_test (p : Exponent) (hp : p.val≠⊤) (d r : ℕ) (hd : d∣N)
    (x : L p) (φ : L p→L[ℂ]ℂ)
    (hx : SupportedOn p (sector (stableLabel N hN) d r) x)
    (hφ : ∀ y,φ (maskOp p (sector (stableLabel N hN) d r) (stableLabel_sector_measurable N hN d r) y)=φ y)
    (j h : ℕ) (s : CopyWord h) :
    (∀ i,descendantVec g (j+1) h s (projectionCoords N hN p hp (j+1+h) x) i≠0→ Nat.ModEq d i.val r) ∧
    (∀ i,descendantVec g (j+1) h s (rawDualCoeffs N hN p (j+1+h) φ) i≠0→ Nat.ModEq d i.val r) := by
  let M:=maskOp p (sector (stableLabel N hN) d r) (stableLabel_sector_measurable N hN d r)
  let l:=j+1+h
  have hP : SupportedOn p (sector (stableLabel N hN) d r) (rawProjection g p hp l x) := by
    apply (supportedOn_iff_mask p _ _ _).mpr
    change M (rawProjection g p hp l x)=rawProjection g p hp l x
    rw [←rawProjection_gradeMask N hN p hp d r l hd x,show M x=x from (supportedOn_iff_mask p _ _ _).mp hx]
  have hv := realize_supported_coords N hN p d r l hd (projectionCoords N hN p hp l x)
    (by rw [←projectionCoords_spec N hN p hp l x]; exact hP)
  have hu (i : Fin ((g).d l)) (hi : rawDualCoeffs N hN p l φ i≠0) : Nat.ModEq d i.val r := by
    by_contra hn
    have hnot : i.val%d≠r := fun he=> hn (by change i.val%d=r%d; rw [←he,Nat.mod_mod])
    have hm : M (rawIndicator p (towerCell g l i))=0 := by
      apply Lp.ext
      filter_upwards [maskOp_ae p _ _ (rawIndicator p (towerCell g l i)),
        rawIndicator_ae p (towerCell g l i),Lp.coeFn_zero ℂ p.val lebesgue] with z hz hI h0
      rw [hz,h0]
      by_cases hzsec : z∈sector (stableLabel N hN) d r
      · rw [Set.indicator_of_mem hzsec,hI]
        apply Set.indicator_of_notMem
        intro hcell
        exact hnot ((stableLabel_cell_mod N hN d hd l i z hcell).symm.trans hzsec)
      · rw [Set.indicator_of_notMem hzsec]
        rfl
    have he : φ (rawIndicator p (towerCell g l i))=0 := by
      rw [←hφ _,show maskOp p _ _ (rawIndicator p (towerCell g l i))=0 from hm,map_zero]
    exact hi (by simp [rawDualCoeffs,he])
  constructor <;> intro i hi
  · exact ((descendant_grade N hN (j+1) h s i).of_dvd hd).symm.trans (hv _ hi)
  · exact ((descendant_grade N hN (j+1) h s i).of_dvd hd).symm.trans (hu _ hi)

/-- Relative Hahn–Banach: the quotient by the closure of the orbit separates
any missing supported vector by a functional already restricted to the
sector. Hence ordinary norm density follows inside that support space. -/
theorem sector_cyclic_of_mask_separation (p : Exponent) (A : Op ℂ (L p)) (U : Set unitInterval)
    (hU : MeasurableSet U) (hinv : ∀ x,SupportedOn p U x→ SupportedOn p U (A x))
    (hsep : ∀ (x : L p) (φ : L p→L[ℂ]ℂ),x≠0→φ≠0→ SupportedOn p U x→
      (∀ y,φ (maskOp p U hU y)=φ y)→∃ q : ℂ[X],φ ((aeval A q) x)≠0) : SectorCyclic p U A := by
  refine ⟨hinv,?_⟩
  intro x y hx hxs hys
  obtain ⟨M,hM,hleast⟩ := closure_orbit_least A x
  have hclosed : IsClosed (M : Set (L p)) := hleast.1.1.1
  have hMs : ∀ z∈M,SupportedOn p U z := by
    let C : Submodule ℂ (L p):=LinearMap.ker ((maskOp p U hU).toLinearMap-LinearMap.id)
    have hC (z : L p) : z∈C↔SupportedOn p U z := by
      change maskOp p U hU z-z=0 ↔ _
      rw [sub_eq_zero,supportedOn_iff_mask p U hU]
    have hCI : ClosedInvariant A C := by
      refine ⟨?_,(Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mpr (fun z hz=> (hC _).mpr (hinv z ((hC _).mp hz)))⟩
      have he : (C : Set (L p))={z | SupportedOn p U z} := Set.ext hC
      rw [he]
      exact supportedOn_closed p U hU
    have hle := hleast.2 ⟨hCI,(hC _).mpr hxs⟩
    exact fun z hz=>(hC _).mp (hle hz)
  by_contra hy
  have hyM : y∉M := by change y ∉ (M : Set (L p)); rwa [show (M : Set (L p))=closure (orbit A x) from hM]
  letI : IsClosed (M : Set (L p)) := hclosed
  let Q : L p→L[ℂ](L p ⧸ M) := M.mkQ.mkContinuous 1 (fun z=> by rw [one_mul]; exact Submodule.Quotient.norm_mk_le M z)
  have hQ0 (z : L p) : Q z=0↔z∈M := Submodule.Quotient.mk_eq_zero M
  obtain ⟨ψ,hψ⟩ := SeparatingDual.exists_ne_zero (R:=ℂ) (fun h0 : Q y=0=> hyM ((hQ0 y).mp h0))
  let P:=maskOp p U hU
  let φ : L p→L[ℂ]ℂ := ψ.comp (Q.comp P)
  have hPy : P y=y := (supportedOn_iff_mask p U hU y).mp hys
  have hφ : φ≠0 := by
    intro he
    apply hψ
    simpa [φ,hPy] using DFunLike.congr_fun he y
  have hrestrict (z : L p) : φ (P z)=φ z := by
    have hpz : P (P z)=P z := (supportedOn_iff_mask p U hU _).mp (maskOp_supported p U hU z)
    simp [φ,hpz]
  obtain ⟨q,hq⟩ := hsep x φ hx hφ hxs hrestrict
  have hm : (aeval A q) x∈M := by
    change (aeval A q) x∈(M : Set (L p))
    rw [hM]
    exact subset_closure ⟨q,rfl⟩
  have hpz : P ((aeval A q) x)=(aeval A q) x := (supportedOn_iff_mask p U hU _).mp (hMs _ hm)
  exact hq (by simp [φ,hpz,(hQ0 _).mpr hm])

/-- Ordinary separation at every finite exponent, in each gcd sector, for
the same actual two-sided tower. -/
theorem powerLimit_sector_cyclic (p : Exponent) (hp : p.val≠⊤) (b : Bool) (k r : ℕ)
    (hk : 0< k) (hr : r< Nat.gcd N k) :
    SectorCyclic p (sector (stableLabel N hN) (Nat.gcd N k) r) ((powerLimit N hN p hp b)^k) := by
  let d:=Nat.gcd N k
  let U:=sector (stableLabel N hN) d r
  have hd : d∣N := Nat.gcd_dvd_left N k
  have hdk : d∣k := Nat.gcd_dvd_right N k
  apply sector_cyclic_of_mask_separation p _ U (stableLabel_sector_measurable N hN d r)
  · intro x hx
    exact powerLimit_sector_invariant N hN p hp b d r k hd hdk hr x hx
  · intro x φ hx hφ hxs hrestrict
    let c : ℂ := ((‖x‖⁻¹ : ℝ):ℂ)
    let e : ℂ := ((‖φ‖⁻¹ : ℝ):ℂ)
    have hc : ‖c • x‖=1 := by simp [c,norm_smul,hx]
    have he : ‖e • φ‖=1 := by simp [e,norm_smul,hφ]
    have hcs : SupportedOn p U (c • x) := by
      apply (supportedOn_iff_mask p U (stableLabel_sector_measurable N hN d r) _).mpr
      rw [map_smul,(supportedOn_iff_mask p U (stableLabel_sector_measurable N hN d r) _).mp hxs]
    have her (z : L p) : (e • φ) (maskOp p U (stableLabel_sector_measurable N hN d r) z)=(e • φ) z := by
      simp [hrestrict]
    have hgrade (j h : ℕ) (w : CopyWord h) : ∃ a : ℕ,
        (∀ i,descendantVec g (j+1) h w (projectionCoords N hN p hp (j+1+h) (c • x)) i≠0→ Nat.ModEq d i.val a) ∧
        (∀ i,descendantVec g (j+1) h w (rawDualCoeffs N hN p (j+1+h) (e • φ)) i≠0→ Nat.ModEq d i.val a) :=
      ⟨r,sector_grade_test N hN p hp d r hd _ _ hcs her j h w⟩
    have hw : FixedReachWindow ((powerLimit N hN p hp b)^k) (rawProjection g p hp)
        (fun n=> nodeGamma N hN (powerNodes N hN n)) (c • x) (e • φ) := by
      cases b
      · exact firstHit_forward_window N hN p hp k hk _ _ hc he hgrade
      · exact firstHit_backward_window N hN p hp k hk _ _ hc he hgrade
    obtain ⟨q,hq⟩ := fixed_reach_window_separates _ _ _ _ _ hc.le he.le
      (fun n=>(rawProjection_spec g p hp n).2)
      (by simpa only [sub_self,norm_zero] using ((tendsto_const_nhds (x:=c • x)).sub (rawProjection_tendsto g p hp (c • x))).norm)
      (powerGamma_tendsto N hN) hw
    refine ⟨q,?_⟩
    intro hz
    have hzero : (e • φ) ((aeval ((powerLimit N hN p hp b)^k) q) (c • x))=0 := by simp [hz]
    rw [hzero] at hq
    simp at hq

end SectorSeparation
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: SectorClassification.lean -/

/-! Exact finite-exponent classification for the concrete tower. The
noncoprime obstruction is an actual nonzero proper closed linear subspace,
not merely an abstract grading condition. Uncompiled source. -/
noncomputable section
open MeasureTheory Filter Polynomial
open scoped ENNReal Topology
namespace PositiveInvariantSubspace.LJW
variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN

/-- A raw basis vector is nonzero on the actual Lebesgue space. -/
theorem rawBasis_ne_zero (p : Exponent) (n : ℕ) (i : Fin ((g).d n)) :
    rawRealize g p n (Pi.single i (1:ℂ))≠0 := by
  classical
  intro he
  have hh : rawLinear g p n (Pi.single i (1:ℂ))=rawLinear g p n 0 := by
    change rawRealize g p n (Pi.single i (1:ℂ))=rawLinear g p n 0
    rw [he,map_zero]
  have hv := congrFun (rawLinear_injective g p n hh) i
  simpa using hv

/-- Masking a basis vector keeps it exactly when the corresponding cell has
that residue. -/
theorem gradeMask_single (d r n : ℕ) (i : Fin ((g).d n)) :
    gradeMask N hN d r n (Pi.single i (1:ℂ))=
      if i.val%d=r then Pi.single i 1 else 0 := by
  classical
  funext j
  by_cases hij : j=i
  · subst j
    by_cases he : i.val%d=r <;> simp [gradeMask,he]
  · by_cases he : i.val%d=r <;> simp [gradeMask,he,Pi.single_eq_of_ne hij]

/-- All powers with a nontrivial gcd have an explicit proper closed
invariant linear subspace, in either adjoint direction. -/
theorem powerLimit_not_transitive_of_gcd_gt_one (p : Exponent) (hp : p.val≠⊤)
    (b : Bool) (k : ℕ) (hg : 1< Nat.gcd N k) :
    ¬TransitiveAt p ((powerLimit N hN p hp b)^k) := by
  classical
  let d:=Nat.gcd N k
  let U:=sector (stableLabel N hN) d 0
  let P:=maskOp p U (stableLabel_sector_measurable N hN d 0)
  have hd : d∣N := Nat.gcd_dvd_left N k
  have hdk : d∣k := Nat.gcd_dvd_right N k
  have hdpos : 0< d := by omega
  have hdle : d≤ N := Nat.le_of_dvd hN hd
  have hone : 1< (g).d 1 := by
    have hdim := level_one_ge_period N hN
    omega
  let i0 : Fin ((g).d 1) := ⟨0,by omega⟩
  let i1 : Fin ((g).d 1) := ⟨1,hone⟩
  let x:=rawRealize g p 1 (Pi.single i0 (1:ℂ))
  let y:=rawRealize g p 1 (Pi.single i1 (1:ℂ))
  have hx0 : x≠0 := rawBasis_ne_zero N hN p 1 i0
  have hy0 : y≠0 := rawBasis_ne_zero N hN p 1 i1
  have hxP : P x=x := by
    dsimp only [P,U,x]
    rw [maskOp_realize N hN p d 0 1 hd,gradeMask_single]
    simp [i0]
  have hyP : P y=0 := by
    dsimp only [P,U,y]
    rw [maskOp_realize N hN p d 0 1 hd,gradeMask_single]
    have hrem : i1.val%d≠0 := by change 1%d≠0; rw [Nat.mod_eq_of_lt hg]; omega
    rw [if_neg hrem]
    exact (rawLinear g p 1).map_zero
  let M : Submodule ℂ (L p):=LinearMap.ker (P.toLinearMap-LinearMap.id)
  have hM (z : L p) : z∈M↔SupportedOn p U z := by
    change P z-z=0↔_
    rw [sub_eq_zero, supportedOn_iff_mask p U (stableLabel_sector_measurable N hN d 0)]
  have hxM : x∈M := (hM x).mpr ((supportedOn_iff_mask p U _ x).mpr hxP)
  have hyM : y∉M := by
    intro hy
    have hh := (supportedOn_iff_mask p U (stableLabel_sector_measurable N hN d 0) y).mp ((hM y).mp hy)
    exact hy0 (hh.symm.trans hyP)
  have hclosed : IsClosed (M : Set (L p)) := by
    rw [show (M : Set (L p))={z | SupportedOn p U z} from Set.ext hM]
    exact supportedOn_closed p U (stableLabel_sector_measurable N hN d 0)
  have hinv : ClosedInvariant ((powerLimit N hN p hp b)^k) M := by
    refine ⟨hclosed,(Module.End.mem_invtSubmodule_iff_forall_mem_of_mem _).mpr ?_⟩
    intro z hz
    apply (hM _).mpr
    exact powerLimit_sector_invariant N hN p hp b d 0 k hd hdk hdpos z ((hM z).mp hz)
  intro ht
  rcases (transitiveAt_iff_closed_invariants p _).mp ht M hinv with he|he
  · rw [he] at hxM
    exact hx0 (by simpa using hxM)
  · exact hyM (by rw [he]; simp)

/-- The exact iff at every finite p, for the same actual graded pair. -/
theorem powerLimit_transitive_iff_coprime (p : Exponent) (hp : p.val≠⊤)
    (b : Bool) (k : ℕ) (hk : 0< k) :
    TransitiveAt p ((powerLimit N hN p hp b)^k)↔Nat.Coprime k N := by
  constructor
  · intro ht
    by_contra hc
    have hpos : 0< Nat.gcd N k := Nat.gcd_pos_of_pos_left k hN
    have hne : Nat.gcd N k≠1 := by
      intro h
      apply hc
      simpa [Nat.Coprime,Nat.gcd_comm] using h
    exact powerLimit_not_transitive_of_gcd_gt_one N hN p hp b k (by omega) ht
  · intro hc
    cases b
    · exact powerLimit_forward_coprime_transitive N hN p hp k hk hc
    · exact powerLimit_backward_coprime_transitive N hN p hp k hk hc

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: RawPointwise.lean -/

/-! Pointwise constraints pass through the actual dense finite-p tower.
The density argument uses clipped raw steps in Lp, never norm density in
L∞. This proves positivity and the essential supremum bound for the true
infinite repeated-copy operator. Uncompiled source. -/
noncomputable section
open MeasureTheory Filter Classical
open scoped ComplexOrder ENNReal Topology Matrix BigOperators
namespace PositiveInvariantSubspace.LJW

/-- A closed pointwise constraint is closed in the finite Lp norm. -/
theorem ae_constraint_closed (p : Exponent) (K : Set ℂ) (hK : IsClosed K) :
    IsClosed {x : L p | ∀ᵐ z ∂lebesgue,x z∈K} := by
  apply IsSeqClosed.isClosed
  intro u f hu huf
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp huf).exists_seq_tendsto_ae
  filter_upwards [hφ,ae_all_iff.mpr (fun n=> hu n)] with z hz hmem
  exact hK.mem_of_tendsto hz (.of_forall fun n=> hmem (φ n))

/-- Membership for a realized raw step with every coefficient in K. -/
theorem rawRealize_constraint (g : CellLayout) (p : Exponent) (n : ℕ)
    (K : Set ℂ) (h0 : (0:ℂ)∈K) (v : RawVec g n) (hv : ∀ i,v i∈K) :
    ∀ᵐ z ∂lebesgue,rawRealize g p n v z∈K := by
  filter_upwards [rawRealize_values g p n v] with z hz
  by_cases h : z∈⋃ i,(towerCell g n i).carrier
  · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
    rw [hz.1 i hi]
    exact hv i
  · rw [hz.2 h]
    exact h0

/-- Approximation preserving a pointwise constraint, by clipping each finite
coefficient. Only a two-Lipschitz distance-to-K estimate is required. -/
theorem rawTail_constraint_closure (g : CellLayout) (p : Exponent) (hp : p.val≠⊤)
    (n : ℕ) (K : Set ℂ) (clip : ℂ→ℂ) (hzero : clip 0=0)
    (hclip : ∀ z,clip z∈K) (hdist : ∀ z w,w∈K→‖clip z-w‖≤2*‖z-w‖)
    (x : L p) (hx : ∀ᵐ z ∂lebesgue,x z∈K) :
    x∈closure {y : L p | ∃ (h : ℕ) (v : RawVec g (n+h)),(∀ i,v i∈K) ∧ y=rawRealize g p (n+h) v} := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (rawTail_dense g p hp n x) (ε/3) (by linarith)
  obtain ⟨h,v,rfl⟩ := Set.mem_iUnion.mp hy
  let a := rawRealize g p (n+h) v
  let b := rawRealize g p (n+h) (fun i=> clip (v i))
  have hb : ‖b-x‖≤2*‖a-x‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [rawRealize_values g p (n+h) v,rawRealize_values g p (n+h) (fun i=> clip (v i)),
      Lp.coeFn_sub b x,Lp.coeFn_sub a x,hx] with z ha hv hbz haz hz
    rw [hbz,haz]
    by_cases hmem : z∈⋃ i,(towerCell g (n+h) i).carrier
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hmem
      change ‖rawRealize g p (n+h) (fun i=> clip (v i)) z-x z‖≤2*‖rawRealize g p (n+h) v z-x z‖
      rw [hv.1 i hi,ha.1 i hi]
      exact hdist (v i) (x z) hz
    · change ‖rawRealize g p (n+h) (fun i=> clip (v i)) z-x z‖≤2*‖rawRealize g p (n+h) v z-x z‖
      rw [hv.2 hmem,ha.2 hmem]
      simpa only [hzero] using hdist 0 (x z) hz
  refine ⟨b,⟨h,fun i=> clip (v i),fun i=> hclip (v i),rfl⟩,?_⟩
  rw [dist_eq_norm,norm_sub_rev]
  have hsmall : ‖a-x‖<ε/3 := by rw [norm_sub_rev]; simpa only [dist_eq_norm,a] using hxy
  linarith

/-- Transfer an entrywise preservation rule on every repeated level to the
true lifted operator. The output constraint is norm closed. -/
theorem rawHat_constraint (g : CellLayout) (p : Exponent) (hp : p.val≠⊤)
    (n : ℕ) (A : RawMatrix g n) (K J : Set ℂ) (clip : ℂ→ℂ)
    (hzero : clip 0=0) (hclip : ∀ z,clip z∈K)
    (hdist : ∀ z w,w∈K→‖clip z-w‖≤2*‖z-w‖)
    (hJ : IsClosed J) (hJ0 : (0:ℂ)∈J)
    (hm : ∀ h (v : RawVec g (n+h)),(∀ i,v i∈K)→∀ i,(rawIter g n A h *ᵥ v) i∈J)
    (x : L p) (hx : ∀ᵐ z ∂lebesgue,x z∈K) : ∀ᵐ z ∂lebesgue,rawHat g p hp n A x z∈J := by
  let D : Set (L p) := {y | ∃ (h : ℕ) (v : RawVec g (n+h)),(∀ i,v i∈K) ∧ y=rawRealize g p (n+h) v}
  let C : Set (L p) := {y | ∀ᵐ z ∂lebesgue,rawHat g p hp n A y z∈J}
  have hC : IsClosed C := (ae_constraint_closed p J hJ).preimage (rawHat g p hp n A).continuous
  have hD : D⊆C := by
    rintro y ⟨h,v,hv,rfl⟩
    change ∀ᵐ z ∂lebesgue,rawHat g p hp n A (rawRealize g p (n+h) v) z∈J
    rw [rawHat_spec g p hp n A h v]
    exact rawRealize_constraint g p (n+h) J hJ0 _ (hm h v hv)
  exact closure_minimal hD hC (rawTail_constraint_closure g p hp n K clip hzero hclip hdist x hx)

/-- Radial clipping to the closed complex disk. This estimate is independent
of dimension and does not require a norm-attaining L∞ representative. -/
def diskClip (C : ℝ) (z : ℂ) : ℂ := if ‖z‖≤ C then z else (C/‖z‖ : ℝ) • z

theorem diskClip_bound (C : ℝ) (hC : 0≤ C) (z : ℂ) : ‖diskClip C z‖≤ C := by
  unfold diskClip
  split
  · assumption
  · rename_i hn
    have hz : 0<‖z‖ := lt_of_le_of_lt hC (lt_of_not_ge hn)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hC hz.le),div_mul_cancel₀ _ hz.ne']

theorem diskClip_distance (C : ℝ) (hC : 0≤ C) (z w : ℂ) (hw : ‖w‖≤ C) :
    ‖diskClip C z-w‖≤2*‖z-w‖ := by
  by_cases hz : ‖z‖≤ C
  · simp only [diskClip,if_pos hz]
    linarith [norm_nonneg (z-w)]
  · have hp : 0<‖z‖ := lt_of_le_of_lt hC (lt_of_not_ge hz)
    have he : ‖diskClip C z-z‖=‖z‖-C := by
      have hsub : diskClip C z-z=(C/‖z‖-1:ℝ) • z := by
        rw [diskClip,if_neg hz,sub_smul,one_smul]
      rw [hsub,norm_smul,Real.norm_eq_abs,
        abs_of_nonpos (by rw [sub_nonpos]; exact (div_le_one hp).mpr (le_of_lt (lt_of_not_ge hz)))]
      field_simp [hp.ne'] <;> ring
    have hn : ‖z‖-C≤‖z-w‖ := by linarith [norm_sub_norm_le z w]
    calc
      _ ≤ ‖diskClip C z-z‖+‖z-w‖ := by
        rw [show diskClip C z-w=(diskClip C z-z)+(z-w) by abel]
        exact norm_add_le _ _
      _ ≤ _ := by rw [he]; linarith

/-- Positive clipping to the actual complex-order positive real ray. -/
def positiveClip (z : ℂ) : ℂ := (max z.re 0:ℝ)

theorem positiveClip_pos (z : ℂ) : 0≤ positiveClip z := by
  unfold positiveClip
  exact_mod_cast (le_max_right z.re 0)

theorem positiveClip_distance (z w : ℂ) (hw : 0≤ w) :
    ‖positiveClip z-w‖≤2*‖z-w‖ := by
  have hr : 0≤ w.re := (Complex.nonneg_iff.mp hw).1
  have hi : w.im=0 := (Complex.nonneg_iff.mp hw).2.symm
  have he : w=(w.re:ℂ) := by apply Complex.ext <;> simp [hi]
  have hn : ‖positiveClip z-w‖=|max z.re 0-w.re| := by
    unfold positiveClip
    conv_lhs => rw [he]
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have ha : |max z.re 0-w.re|≤|z.re-w.re| := by
    by_cases hz : 0≤ z.re
    · rw [max_eq_left hz]
    · rw [max_eq_right (le_of_not_ge hz),abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
      linarith
  have hb : |z.re-w.re|≤‖z-w‖ := by simpa using Complex.abs_re_le_norm (z-w)
  rw [hn]
  linarith [norm_nonneg (z-w)]

theorem rawAlpha_positive (g : CellLayout) (n : ℕ) (A : RawMatrix g n)
    (hA : ∀ i j,0≤ A i j) : ∀ i j,0≤ rawAlpha g n A i j := by
  intro i j
  obtain ⟨a,rfl⟩ := ((g).slots n).surjective i
  obtain ⟨b,rfl⟩ := ((g).slots n).surjective j
  rw [rawAlpha_slots]
  rcases a with ⟨i,s⟩|i <;> rcases b with ⟨j,t⟩|j
  · by_cases h : s=t <;> simp [duplicateMatrix,h,hA]
  · simp [duplicateMatrix]
  · simp [duplicateMatrix]
  · simp [duplicateMatrix]

theorem rawIter_positive (g : CellLayout) (n : ℕ) (A : RawMatrix g n)
    (hA : ∀ i j,0≤ A i j) (h : ℕ) : ∀ i j,0≤ rawIter g n A h i j := by
  induction h with
  | zero=> exact hA
  | succ h ih=> exact rawAlpha_positive g (n+h) _ ih

theorem rawHat_positive (g : CellLayout) (p : Exponent) (hp : p.val≠⊤) (n : ℕ)
    (A : RawMatrix g n) (hA : ∀ i j,0≤ A i j) : LatticePositiveAt p (rawHat g p hp n A) := by
  intro x hx
  apply rawHat_constraint g p hp n A (Set.Ici 0) (Set.Ici 0) positiveClip
    (by simp [positiveClip]) positiveClip_pos positiveClip_distance isClosed_Ici (by simp) _ x hx
  intro h v hv i
  change 0≤(rawIter g n A h *ᵥ v) i
  rw [Matrix.mulVec_apply_eq_sum]
  exact Finset.sum_nonneg (fun j _=> mul_nonneg (rawIter_positive g n A hA h i j) (hv j))

theorem rawHat_essential_bound (g : CellLayout) (p : Exponent) (hp : p.val≠⊤) (n : ℕ)
    (A : RawMatrix g n) (M C : ℝ) (hA : EndpointBound (cellWeight g n) A M) (hC : 0≤ C)
    (x : L p) (hx : ∀ᵐ z ∂lebesgue,‖x z‖≤ C) : ∀ᵐ z ∂lebesgue,‖rawHat g p hp n A x z‖≤ M*C := by
  apply rawHat_constraint g p hp n A {z | ‖z‖≤ C} {z | ‖z‖≤ M*C} (diskClip C)
    (by simp [diskClip,hC]) (diskClip_bound C hC) (diskClip_distance C hC)
    (isClosed_le continuous_norm continuous_const) (by simpa using mul_nonneg hA.1 hC) _ x hx
  intro h v hv i
  exact endpoint_rawInf (cellWeight g (n+h)) (rawIter g n A h) M C
    (rawIter_bound g n A M hA h) hC v hv i

variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN

theorem powerLimit_positive (p : Exponent) (hp : p.val≠⊤) (b : Bool) :
    LatticePositiveAt p (powerLimit N hN p hp b) := by
  intro x hx
  have ht := (ContinuousLinearMap.apply ℂ (L p) x).continuous.continuousAt.tendsto.comp (powerLimit_tendsto N hN p hp b)
  apply (ae_constraint_closed p (Set.Ici 0) isClosed_Ici).mem_of_tendsto ht
  exact .of_forall fun n=> rawHat_positive g p hp n _ (powerStage_positive N hN b n) x hx

theorem powerLimit_essential_bound (p : Exponent) (hp : p.val≠⊤) (b : Bool)
    (C : ℝ) (hC : 0≤ C) (x : L p) (hx : ∀ᵐ z ∂lebesgue,‖x z‖≤ C) :
    ∀ᵐ z ∂lebesgue,‖powerLimit N hN p hp b x z‖≤ C := by
  have ht := (ContinuousLinearMap.apply ℂ (L p) x).continuous.continuousAt.tendsto.comp (powerLimit_tendsto N hN p hp b)
  apply (ae_constraint_closed p {z | ‖z‖≤ C} (isClosed_le continuous_norm continuous_const)).mem_of_tendsto ht
  apply Filter.Eventually.of_forall
  intro n
  filter_upwards [rawHat_essential_bound g p hp n _ _ C (powerStage_bound N hN b n) hC x hx] with z hz
  exact hz.trans (mul_le_of_le_one_left hC (powerNodes N hN n).strict.le)

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: PowerTowerInfinity.lean -/

/-! The infinity endpoint is the restriction of the actual L¹ operator,
with its essential-supremum bound. No finite-step norm density in L∞ is
asserted. The whole operator sequence converges in operator norm there by
its uniform endpoint error bound. Uncompiled source. -/
noncomputable section
open MeasureTheory Filter Polynomial
open scoped ENNReal Topology ComplexOrder
namespace PositiveInvariantSubspace.LJW

/-- An actual L∞ vector satisfies its essential bound almost everywhere. -/
theorem infExp_ae_bound (x : L infExp) : ∀ᵐ z ∂lebesgue,‖x z‖≤‖x‖ := by
  have ht : eLpNormEssSup (⇑x) lebesgue≠⊤ := by
    rw [←eLpNorm_exponent_top (Lp.aestronglyMeasurable x)]
    exact Lp.eLpNorm_ne_top x
  filter_upwards [ae_le_eLpNormEssSup (f:=⇑x) (μ:=lebesgue)] with z hz
  have h := ENNReal.toReal_mono ht hz
  rw [Lp.norm_def]
  change ‖x z‖ ≤ (eLpNorm (⇑x) ⊤ lebesgue).toReal
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable x)]
  simpa only [toReal_enorm] using h

theorem oneExp_finite : oneExp.val ≠ ⊤ := by norm_num [oneExp]

theorem infExp_norm_le {x : L infExp} {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ᵐ z ∂lebesgue, ‖x z‖ ≤ C) : ‖x‖ ≤ C := by
  simpa [infExp] using Lp.norm_le_of_ae_bound (f:=x) hC hx

/-- Boundedness of an L¹ operator on the L∞ part of L¹. -/
def PreservesEssentialBound (A : Op ℂ (L oneExp)) (M : ℝ) : Prop :=
  ∀ (C : ℝ),0≤ C→∀ x : L oneExp,
    (∀ᵐ z ∂lebesgue,‖x z‖≤ C)→∀ᵐ z ∂lebesgue,‖A x z‖≤ M*C

theorem infRestriction_bound_ae (A : Op ℂ (L oneExp)) (M : ℝ)
    (hA : PreservesEssentialBound A M) (x : L infExp) :
    ∀ᵐ z ∂lebesgue,‖A (intoOne infExp x) z‖≤ M*‖x‖ := by
  apply hA ‖x‖ (norm_nonneg _) (intoOne infExp x)
  filter_upwards [intoOne_ae infExp x,infExp_ae_bound x] with z hz hx
  simpa only [hz] using! hx

def infRestrictionVal (A : Op ℂ (L oneExp)) (M : ℝ)
    (hA : PreservesEssentialBound A M) (x : L infExp) : L infExp :=
  ⟨(A (intoOne infExp x)).val,Lp.mem_Lp_of_ae_bound (M*‖x‖) (infRestriction_bound_ae A M hA x)⟩

theorem infRestrictionVal_ae (A : Op ℂ (L oneExp)) (M : ℝ)
    (hA : PreservesEssentialBound A M) (x : L infExp) :
    ⇑(infRestrictionVal A M hA x)=ᵐ[lebesgue] ⇑(A (intoOne infExp x)) := by rfl

theorem intoOne_infRestrictionVal (A : Op ℂ (L oneExp)) (M : ℝ)
    (hA : PreservesEssentialBound A M) (x : L infExp) :
    intoOne infExp (infRestrictionVal A M hA x)=A (intoOne infExp x) :=
  Lp.ext ((intoOne_ae infExp _).trans (infRestrictionVal_ae A M hA x))

def infRestrictionLinear (A : Op ℂ (L oneExp)) (M : ℝ)
    (hA : PreservesEssentialBound A M) : L infExp→ₗ[ℂ]L infExp where
  toFun:=infRestrictionVal A M hA
  map_add' x y:=by
    apply intoOne_injective infExp
    simp only [map_add,intoOne_infRestrictionVal]
  map_smul' c x:=by
    apply intoOne_injective infExp
    simp only [RingHom.id_apply,map_smul,intoOne_infRestrictionVal]

/-- Canonical restriction, with exactly the same underlying L¹ action. -/
def infRestriction (A : Op ℂ (L oneExp)) (M : ℝ) (hM : 0≤ M)
    (hA : PreservesEssentialBound A M) : Op ℂ (L infExp) :=
  (infRestrictionLinear A M hA).mkContinuous M (fun x=> by
    change ‖infRestrictionVal A M hA x‖≤ M*‖x‖
    apply infExp_norm_le (mul_nonneg hM (norm_nonneg x))
    filter_upwards [infRestrictionVal_ae A M hA x,infRestriction_bound_ae A M hA x] with z hz hx
    simpa only [hz] using! hx)

theorem intoOne_infRestriction (A : Op ℂ (L oneExp)) (M : ℝ) (hM : 0≤ M)
    (hA : PreservesEssentialBound A M) (x : L infExp) :
    intoOne infExp (infRestriction A M hM hA x)=A (intoOne infExp x) :=
  intoOne_infRestrictionVal A M hA x

theorem infRestriction_norm (A : Op ℂ (L oneExp)) (M : ℝ) (hM : 0≤ M)
    (hA : PreservesEssentialBound A M) : ‖infRestriction A M hM hA‖≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  apply infExp_norm_le (mul_nonneg hM (norm_nonneg x))
  filter_upwards [infRestrictionVal_ae A M hA x,infRestriction_bound_ae A M hA x] with z hz hx
  simpa only [hz] using! hx

/-- The essential bound for a difference determines its infinity operator
norm; this is how uniform convergence is proved. -/
theorem infIntertwined_norm (A : Op ℂ (L oneExp)) (U : Op ℂ (L infExp))
    (hU : ∀ x,intoOne infExp (U x)=A (intoOne infExp x))
    (M : ℝ) (hM : 0≤ M) (hA : PreservesEssentialBound A M) : ‖U‖≤ M := by
  have he : U=infRestriction A M hM hA := by
    ext x : 1
    apply intoOne_injective infExp
    rw [hU,intoOne_infRestriction]
  rw [he]
  exact infRestriction_norm A M hM hA

variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN
local notation "s" => powerNodes N hN
local notation "h1" => oneExp_finite

/-- The infinity limit and stages are restrictions of their L¹ counterparts. -/
def powerLimitInf (b : Bool) : Op ℂ (L infExp) :=
  infRestriction (powerLimit N hN oneExp h1 b) 1 zero_le_one (by
    intro C hC x hx
    simpa only [one_mul] using powerLimit_essential_bound N hN oneExp h1 b C hC x hx)

def powerStageInf (b : Bool) (n : ℕ) : Op ℂ (L infExp) :=
  infRestriction (powerStageOp N hN oneExp h1 b n) (s n).M (powerStage_bound N hN b n).1
    (fun C hC x hx => rawHat_essential_bound g oneExp h1 n _ (s n).M C (powerStage_bound N hN b n) hC x hx)

theorem intoOne_powerLimitInf (b : Bool) (x : L infExp) :
    intoOne infExp (powerLimitInf N hN b x)=powerLimit N hN oneExp h1 b (intoOne infExp x) :=
  intoOne_infRestriction _ _ _ _ x

theorem intoOne_powerStageInf (b : Bool) (n : ℕ) (x : L infExp) :
    intoOne infExp (powerStageInf N hN b n x)=powerStageOp N hN oneExp h1 b n (intoOne infExp x) :=
  intoOne_infRestriction _ _ _ _ x

theorem powerLimitInf_contract (b : Bool) : ‖powerLimitInf N hN b‖≤1 := infRestriction_norm _ _ _ _

theorem powerStageInf_contract (b : Bool) (n : ℕ) : ‖powerStageInf N hN b n‖≤1 :=
  (infRestriction_norm _ _ _ _).trans (s n).strict.le

theorem powerLimitInf_positive (b : Bool) : LatticePositiveAt infExp (powerLimitInf N hN b) := by
  intro x hx
  have h : ∀ᵐ z ∂lebesgue,0≤ intoOne infExp x z := by
    filter_upwards [hx,intoOne_ae infExp x] with z hz he
    simpa only [he] using hz
  filter_upwards [powerLimit_positive N hN oneExp h1 b _ h,
    intoOne_ae infExp (powerLimitInf N hN b x)] with z hz he
  rw [intoOne_powerLimitInf] at he
  rwa [←he]

theorem powerStageInf_step (b : Bool) (n : ℕ) :
    ‖powerStageInf N hN b (n+1)-powerStageInf N hN b n‖≤(s (n+1)).delta := by
  apply infIntertwined_norm (powerStageOp N hN oneExp h1 b (n+1)-powerStageOp N hN oneExp h1 b n)
  · intro x
    rw [ContinuousLinearMap.sub_apply,map_sub,intoOne_powerStageInf,intoOne_powerStageInf,ContinuousLinearMap.sub_apply]
  · exact (powerStage_close N hN b n).1
  · intro C hC x hx
    have he : powerStageOp N hN oneExp h1 b (n+1)-powerStageOp N hN oneExp h1 b n=
        rawHat g oneExp h1 (n+1) (powerStageMatrix N hN b (n+1)-rawAlpha g n (powerStageMatrix N hN b n)) := by
      unfold powerStageOp
      rw [rawHat_sub,rawHat_shift]
    rw [he]
    exact rawHat_essential_bound g oneExp h1 (n+1) _ _ C (powerStage_close N hN b n) hC x hx

theorem powerStageInf_cauchy (b : Bool) : CauchySeq (powerStageInf N hN b) := by
  apply cauchySeq_of_le_geometric (1/2) (s 1).delta (by norm_num)
  intro n
  rw [dist_comm,dist_eq_norm]
  exact (powerStageInf_step N hN b n).trans (by
    have h := powerNodes_delta_decay N hN 1 n
    rw [Nat.add_comm 1 n] at h
    simpa [dyadic] using h)

/-- Uniform operator norm convergence at infinity, identified through the
continuous injection into L¹, not by an erroneous L∞ step-density lemma. -/
theorem powerLimitInf_tendsto (b : Bool) :
    Tendsto (powerStageInf N hN b) atTop (𝓝 (powerLimitInf N hN b)) := by
  obtain ⟨U,hU⟩ := cauchySeq_tendsto_of_complete (powerStageInf_cauchy N hN b)
  suffices he : U=powerLimitInf N hN b by rwa [←he]
  ext x : 1
  apply intoOne_injective infExp
  rw [intoOne_powerLimitInf]
  have hleft := ((intoOne infExp).continuous.continuousAt.tendsto.comp
    ((ContinuousLinearMap.apply ℂ (L infExp) x).continuous.continuousAt.tendsto.comp hU))
  have hright := (ContinuousLinearMap.apply ℂ (L oneExp) (intoOne infExp x)).continuous.continuousAt.tendsto.comp
    (powerLimit_tendsto N hN oneExp h1 b)
  apply tendsto_nhds_unique hleft
  apply hright.congr
  intro n
  exact (intoOne_powerStageInf N hN b n x).symm

theorem intoOne_intertwine_pow (A : Op ℂ (L oneExp)) (U : Op ℂ (L infExp))
    (hU : ∀ x,intoOne infExp (U x)=A (intoOne infExp x)) (k : ℕ) (x : L infExp) :
    intoOne infExp ((U^k) x)=(A^k) (intoOne infExp x) := by
  induction k with
  | zero=> simp
  | succ k ih=> rw [pow_succ',pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hU,ih]

theorem powerStageInf_nil (b : Bool) (n : ℕ) : (powerStageInf N hN b n)^((g).d n)=0 := by
  ext x : 1
  apply intoOne_injective infExp
  rw [intoOne_intertwine_pow _ _ (intoOne_powerStageInf N hN b n),powerStageOp_nil N hN oneExp h1 b n]
  simp

theorem powerLimitInf_tail (b : Bool) (n : ℕ) :
    ‖powerLimitInf N hN b-powerStageInf N hN b n‖≤2*(s (n+1)).delta := by
  have hh : Tendsto (fun k : ℕ=> powerStageInf N hN b (n+k)) atTop (𝓝 (powerLimitInf N hN b)) := by
    have hs : Tendsto (fun k : ℕ=> n+k) atTop atTop := by simpa [Nat.add_comm] using tendsto_add_atTop_nat n
    exact (powerLimitInf_tendsto N hN b).comp hs
  have bound (k : ℕ) : dist (powerStageInf N hN b (n+k)) (powerStageInf N hN b (n+k+1))
      ≤(s (n+1)).delta*(1/2:ℝ)^k := by
    rw [dist_comm,dist_eq_norm]
    exact (powerStageInf_step N hN b (n+k)).trans (by
      rw [show n+k+1 = n+1+k by omega]
      simpa [dyadic] using powerNodes_delta_decay N hN (n+1) k)
  have h := dist_le_of_le_geometric_of_tendsto₀ (1/2) _ (by norm_num) bound hh
  norm_num [dist_comm,dist_eq_norm,div_eq_mul_inv,mul_comm] at h ⊢
  exact h

theorem powerLimitInf_power_rate (b : Bool) (n : ℕ) :
    ‖(powerLimitInf N hN b)^((g).d n)‖≤ dyadic ((n+1)*(g).d n) := by
  have he := contraction_power_difference (powerLimitInf N hN b) (powerStageInf N hN b n)
    (powerLimitInf_contract N hN b) (powerStageInf_contract N hN b n) ((g).d n)
  rw [powerStageInf_nil N hN b n,sub_zero] at he
  calc
    _ ≤ ((g).d n:ℝ)*‖powerLimitInf N hN b-powerStageInf N hN b n‖ := he
    _ ≤ ((g).d n:ℝ)*(2*(s (n+1)).delta) := mul_le_mul_of_nonneg_left (powerLimitInf_tail N hN b n) (by positivity)
    _ = 2*((g).d n:ℝ)*(s (n+1)).delta := by ring
    _ ≤ _ := (powerNodes_budget N hN n).2.2

theorem powerLimitInf_quasinilpotent (b : Bool) : spectralRadius ℂ (powerLimitInf N hN b)=0 := by
  let T := powerLimitInf N hN b
  have bound (n : ℕ) : spectralRadius ℂ T≤ ENNReal.ofReal (dyadic (n+1)) := by
    have hd : 0< (g).d n := (powerDimSeq N hN n).property.1
    apply (ENNReal.rpow_le_rpow_iff (show 0<((g).d n:ℝ) by exact_mod_cast hd)).mp
    rw [ENNReal.rpow_natCast,ENNReal.rpow_natCast,←ENNReal.ofReal_pow (by unfold dyadic; positivity)]
    calc
      spectralRadius ℂ T^((g).d n) ≤ spectralRadius ℂ (T^((g).d n)) := spectrum.spectralRadius_pow_le _ _ hd.ne'
      _ ≤ _ := spectralRadius_le_nnnorm _
      _ = ENNReal.ofReal ‖T^((g).d n)‖ := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (dyadic (n+1)^((g).d n)) := by
        apply ENNReal.ofReal_le_ofReal
        simpa [T,dyadic,pow_mul] using powerLimitInf_power_rate N hN b n
  have hz : Tendsto (fun n=> dyadic (n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  exact le_antisymm (by simpa using ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto 0).comp hz) bound) bot_le

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalTowerLimit.lean -/

/-! Actual finite-p norm limits of the new envelope-dependent recursive matrices; applies the same lift and norm-limit arguments as the power tower, with the strengthened budgets. Uncompiled source. -/
noncomputable section
open MeasureTheory Filter Polynomial Classical
open scoped Matrix BigOperators ComplexOrder Topology ENNReal
namespace PositiveInvariantSubspace.LJW

variable (B : ℕ→ℝ) (hB : ∀ j,1≤ B j)
local notation "g" => powerCellLayout 1 zero_lt_one
local notation "s" => formalNodes B hB

/-- The two sequences are determined by the same constructed finite matrices,
not separately chosen limits for each p. `b=true` denotes the paired adjoint
matrix sequence. -/
def formalStageMatrix (b : Bool) (n : ℕ) : RawMatrix g n :=
  if b then rawAdjoint (cellWeight g n) (s n).t else (s n).t

theorem formalStage_bound (b : Bool) (n : ℕ) :
    EndpointBound (cellWeight g n) (formalStageMatrix B hB b n) (s n).M := by
  cases b
  · exact (s n).bound
  · exact rawAdjoint_bound _ (cellWeight_pos g n) _ _ (s n).bound

theorem formalStage_positive (b : Bool) (n : ℕ) :
    ∀ i j,0≤ formalStageMatrix B hB b n i j := by
  cases b
  · exact (s n).positive
  · exact rawAdjoint_positive' _ (cellWeight_pos g n) _ (s n).positive

theorem formalStage_nil (b : Bool) (n : ℕ) :
    formalStageMatrix B hB b n^((g).d n)=0 := by
  have hn := rawLower_nilpotent (s n).t (s n).lower
  cases b
  · exact hn
  · simp only [formalStageMatrix,if_true]
    rw [←rawAdjoint_pow' _ (cellWeight_pos g n),hn,rawAdjoint_zero']

theorem formalStage_close (b : Bool) (n : ℕ) :
    EndpointBound (cellWeight g (n+1))
      (formalStageMatrix B hB b (n+1)-rawAlpha g n (formalStageMatrix B hB b n)) (s (n+1)).delta := by
  have h := (formalNodes_follows B hB n).close
  cases b
  · exact h
  · simp only [formalStageMatrix,if_true]
    rw [←rawAlpha_adjoint,←rawAdjoint_sub']
    exact rawAdjoint_bound _ (cellWeight_pos g (n+1)) _ _ h

variable (p : Exponent) (hp : p.val≠⊤)

def formalStageOp (b : Bool) (n : ℕ) : Op ℂ (L p) :=
  rawHat g p hp n (formalStageMatrix B hB b n)

theorem formalStageOp_contract (b : Bool) (n : ℕ) : ‖formalStageOp B hB p hp b n‖≤1 :=
  (rawHat_bound g p hp n _ _ (formalStage_bound B hB b n)).trans (s n).strict.le

theorem formalStageOp_step (b : Bool) (n : ℕ) :
    ‖formalStageOp B hB p hp b (n+1)-formalStageOp B hB p hp b n‖≤(s (n+1)).delta :=
  rawHat_step_bound g p hp n _ _ _ (formalStage_close B hB b n)

theorem formalStageOp_cauchy (b : Bool) : CauchySeq (formalStageOp B hB p hp b) := by
  apply cauchySeq_of_le_geometric (1/2) (s 1).delta (by norm_num)
  intro n
  rw [dist_comm,dist_eq_norm]
  exact (formalStageOp_step B hB p hp b n).trans (by
    have h := formalNodes_delta_decay B hB 1 n
    rw [Nat.add_comm 1 n] at h
    simpa [dyadic] using h)

theorem formalLimit_exists (b : Bool) :
    ∃ T : Op ℂ (L p), Tendsto (formalStageOp B hB p hp b) atTop (𝓝 T) :=
  cauchySeq_tendsto_of_complete (formalStageOp_cauchy B hB p hp b)

/-- A genuine norm limit at a finite exponent, not a finite-rank compression
nor an assumed positive operator. The choice is uniquely determined. -/
def formalLimit (b : Bool) : Op ℂ (L p) := (formalLimit_exists B hB p hp b).choose

theorem formalLimit_tendsto (b : Bool) :
    Tendsto (formalStageOp B hB p hp b) atTop (𝓝 (formalLimit B hB p hp b)) :=
  (formalLimit_exists B hB p hp b).choose_spec

theorem formalLimit_contract (b : Bool) : ‖formalLimit B hB p hp b‖≤1 :=
  le_of_tendsto (formalLimit_tendsto B hB p hp b).norm
    (.of_forall (formalStageOp_contract B hB p hp b))

/-- Exact 2δ_(n+1) error bound for both directions and every finite p. -/
theorem formalLimit_tail (b : Bool) (n : ℕ) :
    ‖formalLimit B hB p hp b-formalStageOp B hB p hp b n‖≤2*(s (n+1)).delta := by
  have hh : Tendsto (fun k : ℕ=> formalStageOp B hB p hp b (n+k)) atTop
      (𝓝 (formalLimit B hB p hp b)) := by
    have hs : Tendsto (fun k : ℕ=> n+k) atTop atTop := by simpa [Nat.add_comm] using tendsto_add_atTop_nat n
    exact (formalLimit_tendsto B hB p hp b).comp hs
  have bound (k : ℕ) : dist (formalStageOp B hB p hp b (n+k)) (formalStageOp B hB p hp b (n+k+1))
      ≤(s (n+1)).delta*(1/2:ℝ)^k := by
    rw [dist_comm,dist_eq_norm]
    exact (formalStageOp_step B hB p hp b (n+k)).trans (by
      rw [show n+k+1 = n+1+k by omega]
      simpa [dyadic] using formalNodes_delta_decay B hB (n+1) k)
  have h := dist_le_of_le_geometric_of_tendsto₀ (1/2) _ (by norm_num) bound hh
  norm_num [dist_comm,dist_eq_norm,div_eq_mul_inv,mul_comm] at h ⊢
  exact h

theorem formalStageOp_nil (b : Bool) (n : ℕ) : (formalStageOp B hB p hp b n)^((g).d n)=0 := by
  have hd : 0< (g).d n := (powerDimSeq 1 zero_lt_one n).property.1
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  unfold formalStageOp
  rw [hj]
  exact rawHat_nilpotent g p hp n _ j (by rw [show j+1 = (g).d n from hj.symm]; exact formalStage_nil B hB b n)

theorem formalLimit_power_rate (b : Bool) (n : ℕ) :
    ‖(formalLimit B hB p hp b)^((g).d n)‖≤ dyadic ((n+1)*(g).d n) := by
  have he := contraction_power_difference (formalLimit B hB p hp b) (formalStageOp B hB p hp b n)
    (formalLimit_contract B hB p hp b) (formalStageOp_contract B hB p hp b n) ((g).d n)
  rw [formalStageOp_nil B hB p hp b n,sub_zero] at he
  calc
    _ ≤ ((g).d n:ℝ)*‖formalLimit B hB p hp b-formalStageOp B hB p hp b n‖ := he
    _ ≤ ((g).d n:ℝ)*(2*(s (n+1)).delta) := mul_le_mul_of_nonneg_left (formalLimit_tail B hB p hp b n) (by positivity)
    _ = 2*((g).d n:ℝ)*(s (n+1)).delta := by ring
    _ ≤ _ := (formalNodes_budget B hB n).2.1

/-- Both limit directions are actually quasinilpotent on each finite Lp.
Adapt the pinned upstream `limit_quasinilpotent`, keeping the true dimensions. -/
theorem formalLimit_quasinilpotent (b : Bool) : spectralRadius ℂ (formalLimit B hB p hp b)=0 := by
  let T := formalLimit B hB p hp b
  have bound (n : ℕ) : spectralRadius ℂ T≤ ENNReal.ofReal (dyadic (n+1)) := by
    have hd : 0< (g).d n := (powerDimSeq 1 zero_lt_one n).property.1
    apply (ENNReal.rpow_le_rpow_iff (show 0<((g).d n:ℝ) by exact_mod_cast hd)).mp
    rw [ENNReal.rpow_natCast,ENNReal.rpow_natCast,←ENNReal.ofReal_pow (by unfold dyadic; positivity)]
    calc
      spectralRadius ℂ T^((g).d n) ≤ spectralRadius ℂ (T^((g).d n)) := spectrum.spectralRadius_pow_le _ _ hd.ne'
      _ ≤ _ := spectralRadius_le_nnnorm _
      _ = ENNReal.ofReal ‖T^((g).d n)‖ := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (dyadic (n+1)^((g).d n)) := by
        apply ENNReal.ofReal_le_ofReal
        simpa [T,dyadic,pow_mul] using formalLimit_power_rate B hB p hp b n
  have hz : Tendsto (fun n=> dyadic (n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  exact le_antisymm (by simpa using ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto 0).comp hz) bound) bot_le

theorem formalLimit_positive (p : Exponent) (hp : p.val≠⊤) (b : Bool) :
    LatticePositiveAt p (formalLimit B hB p hp b) := by
  intro x hx
  have ht := (ContinuousLinearMap.apply ℂ (L p) x).continuous.continuousAt.tendsto.comp (formalLimit_tendsto B hB p hp b)
  apply (ae_constraint_closed p (Set.Ici 0) isClosed_Ici).mem_of_tendsto ht
  exact .of_forall fun n=> rawHat_positive g p hp n _ (formalStage_positive B hB b n) x hx

theorem formalLimit_essential_bound (p : Exponent) (hp : p.val≠⊤) (b : Bool)
    (C : ℝ) (hC : 0≤ C) (x : L p) (hx : ∀ᵐ z ∂lebesgue,‖x z‖≤ C) :
    ∀ᵐ z ∂lebesgue,‖formalLimit B hB p hp b x z‖≤ C := by
  have ht := (ContinuousLinearMap.apply ℂ (L p) x).continuous.continuousAt.tendsto.comp (formalLimit_tendsto B hB p hp b)
  apply (ae_constraint_closed p {z | ‖z‖≤ C} (isClosed_le continuous_norm continuous_const)).mem_of_tendsto ht
  apply Filter.Eventually.of_forall
  intro n
  filter_upwards [rawHat_essential_bound g p hp n _ _ C (formalStage_bound B hB b n) hC x hx] with z hz
  exact hz.trans (mul_le_of_le_one_left hC (formalNodes B hB n).strict.le)

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: PowerTowerPairing.lean -/

/-! Assemble the common compatible family, prove the actual integral adjoint
identity on all conjugate exponents, and transfer finite-p cyclicity to
weak-star cyclicity of the infinity endpoint. Uncompiled proof source. -/
noncomputable section
open MeasureTheory Filter Polynomial Classical
open scoped ENNReal Topology BigOperators
namespace PositiveInvariantSubspace.LJW

/-- The real-bilinear pointwise complex pairing, with norm at most one. -/
def pointPair : ℂ→L[ℝ]ℂ→L[ℝ]ℂ :=
  (LinearMap.mk₂ ℝ (fun z w : ℂ=> z*star w)
    (by intro z u w; simp [add_mul])
    (by intro c z w; simp [Complex.real_smul]; ring)
    (by intro z w u; simp [mul_add])
    (by intro c z w; simp [Complex.real_smul]; ring)).mkContinuous₂ 1 (by
      intro z w
      simp [norm_mul])

@[simp] theorem pointPair_apply (z w : ℂ) : pointPair z w=z*star w := rfl

/-- Hölder gives a continuous real bilinear pairing, including 1/∞.
The complex sesquilinear identities below come from the actual integral. -/
def pairCLM (p q : Exponent) (h : p.val⁻¹+q.val⁻¹=1) : L p→L[ℝ]L q→L[ℝ]ℂ := by
  letI : ENNReal.HolderConjugate p.val q.val := (ENNReal.holderConjugate_iff).mpr h
  exact ContinuousLinearMap.lpPairing lebesgue p.val q.val pointPair

theorem pairCLM_apply (p q : Exponent) (h : p.val⁻¹+q.val⁻¹=1) (x : L p) (y : L q) :
    pairCLM p q h x y=pairing p q x y := by
  letI : ENNReal.HolderConjugate p.val q.val := (ENNReal.holderConjugate_iff).mpr h
  unfold pairCLM pairing
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  rfl

theorem pairing_continuous (p q : Exponent) (h : p.val⁻¹+q.val⁻¹=1) :
    Continuous (fun z : L p×L q=> pairing p q z.1 z.2) := by
  simp_rw [←pairCLM_apply p q h]
  fun_prop

theorem pairing_congr (p q r s : Exponent) (x : L p) (y : L q) (u : L r) (v : L s)
    (hx : ⇑x=ᵐ[lebesgue]⇑u) (hy : ⇑y=ᵐ[lebesgue]⇑v) :
    pairing p q x y=pairing r s u v := by
  apply integral_congr_ae
  filter_upwards [hx,hy] with z hz hw
  rw [hz,hw]

theorem pairing_add_left (p q : Exponent) (h : p.val⁻¹+q.val⁻¹=1) (x u : L p) (y : L q) :
    pairing p q (x+u) y=pairing p q x y+pairing p q u y := by
  simp only [←pairCLM_apply p q h,map_add,ContinuousLinearMap.add_apply]

theorem pairing_add_right (p q : Exponent) (h : p.val⁻¹+q.val⁻¹=1) (x : L p) (y v : L q) :
    pairing p q x (y+v)=pairing p q x y+pairing p q x v := by
  simp only [←pairCLM_apply p q h,map_add]

theorem pairing_zero_left (p q : Exponent) (y : L q) : pairing p q 0 y=0 := by
  unfold pairing
  refine Eq.trans ?_ (show (∫ _z : unitInterval, (0:ℂ) ∂lebesgue) = 0 by simp)
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero ℂ p.val lebesgue] with z hz
  change _ = (0:ℂ) at hz
  rw [hz,zero_mul]

theorem pairing_zero_right (p q : Exponent) (x : L p) : pairing p q x 0=0 := by
  unfold pairing
  refine Eq.trans ?_ (show (∫ _z : unitInterval, (0:ℂ) ∂lebesgue) = 0 by simp)
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_zero ℂ q.val lebesgue] with z hz
  change _ = (0:ℂ) at hz
  rw [hz,star_zero,mul_zero]

theorem pairing_smul_left (p q : Exponent) (c : ℂ) (x : L p) (y : L q) :
    pairing p q (c • x) y=c*pairing p q x y := by
  unfold pairing
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c x] with z hz
  simp [hz,mul_assoc]

theorem pairing_smul_right (p q : Exponent) (c : ℂ) (x : L p) (y : L q) :
    pairing p q x (c • y)=star c*pairing p q x y := by
  unfold pairing
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c y] with z hz
  simp only [hz,Pi.smul_apply,smul_eq_mul,star_mul]
  ring

/-- Product integrability used for the genuine nondegenerate endpoint
pairing. This follows from Hölder, not from an assumed duality theorem. -/
theorem pairing_integrable (p q : Exponent) (h : p.val⁻¹+q.val⁻¹=1) (x : L p) (y : L q) :
    Integrable (fun z=> x z*star (y z)) lebesgue := by
  letI : ENNReal.HolderConjugate p.val q.val := (ENNReal.holderConjugate_iff).mpr h
  have hm : MemLp (fun z=> pointPair (x z) (y z)) 1 lebesgue :=
    pointPair.memLp_of_bilin 1 (Lp.memLp x) (Lp.memLp y)
  exact memLp_one_iff_integrable.mp (by simpa using hm)

section Tower
variable (N : ℕ) (hN : 0< N)
local notation "g" => powerCellLayout N hN
local notation "h1" => oneExp_finite

/-- Both directions are paired, not just a single forward matrix. -/
theorem rawAdjoint_twice (n : ℕ) (A : RawMatrix g n) :
    rawAdjoint (cellWeight g n) (rawAdjoint (cellWeight g n) A)=A := by
  ext i j
  unfold rawAdjoint
  simp only [star_mul,star_star,Complex.star_def,Complex.conj_ofReal,starRingEnd_self_apply]
  push_cast
  field_simp [show (cellWeight g n i:ℂ)≠0 from Complex.ofReal_ne_zero.mpr (cellWeight_pos g n i).ne',
    show (cellWeight g n j:ℂ)≠0 from Complex.ofReal_ne_zero.mpr (cellWeight_pos g n j).ne'] <;> ring

theorem powerStageMatrix_adjoint (b : Bool) (n : ℕ) :
    rawAdjoint (cellWeight g n) (powerStageMatrix N hN b n)=powerStageMatrix N hN (!b) n := by
  cases b
  · rfl
  · exact rawAdjoint_twice N hN n _

/-- Pairing on the actual finite-p limits: approximate both inputs at a
common level and use continuity. In particular the two inputs are not
assumed to be supported on a common finite step level. -/
theorem powerStage_pair_finite (p q : Exponent) (hp : p.val≠⊤) (hq : q.val≠⊤)
    (hc : p.val⁻¹+q.val⁻¹=1) (b : Bool) (n : ℕ) (x : L p) (y : L q) :
    pairing p q (powerStageOp N hN p hp b n x) y=
      pairing p q x (powerStageOp N hN q hq (!b) n y) := by
  let X := fun k=> rawProjection g p hp (n+k) x
  let Y := fun k=> rawProjection g q hq (n+k) y
  have hs : Tendsto (fun k : ℕ=> n+k) atTop atTop := by simpa [Nat.add_comm] using tendsto_add_atTop_nat n
  have hX : Tendsto X atTop (𝓝 x) := (rawProjection_tendsto g p hp x).comp hs
  have hY : Tendsto Y atTop (𝓝 y) := (rawProjection_tendsto g q hq y).comp hs
  have he (k : ℕ) : pairing p q (powerStageOp N hN p hp b n (X k)) (Y k)=
      pairing p q (X k) (powerStageOp N hN q hq (!b) n (Y k)) := by
    dsimp only [X,Y]
    rw [projectionCoords_spec N hN p hp (n+k) x,projectionCoords_spec N hN q hq (n+k) y]
    unfold powerStageOp
    rw [←powerStageMatrix_adjoint N hN b n]
    exact rawHat_pair_step g p q hp hq n k _ _ _
  have hl := (pairing_continuous p q hc).continuousAt.tendsto.comp
    (((powerStageOp N hN p hp b n).continuous.continuousAt.tendsto.comp hX).prodMk_nhds hY)
  have hr := (pairing_continuous p q hc).continuousAt.tendsto.comp
    (hX.prodMk_nhds ((powerStageOp N hN q hq (!b) n).continuous.continuousAt.tendsto.comp hY))
  exact tendsto_nhds_unique hl (hr.congr (fun k=>(he k).symm))

theorem powerLimit_pair_finite (p q : Exponent) (hp : p.val≠⊤) (hq : q.val≠⊤)
    (hc : p.val⁻¹+q.val⁻¹=1) (b : Bool) (x : L p) (y : L q) :
    pairing p q (powerLimit N hN p hp b x) y=
      pairing p q x (powerLimit N hN q hq (!b) y) := by
  have hX := (ContinuousLinearMap.apply ℂ (L p) x).continuous.continuousAt.tendsto.comp (powerLimit_tendsto N hN p hp b)
  have hY := (ContinuousLinearMap.apply ℂ (L q) y).continuous.continuousAt.tendsto.comp (powerLimit_tendsto N hN q hq (!b))
  have hl := (pairing_continuous p q hc).continuousAt.tendsto.comp (hX.prodMk_nhds (tendsto_const_nhds (x:=y)))
  have hr := (pairing_continuous p q hc).continuousAt.tendsto.comp ((tendsto_const_nhds (x:=x)).prodMk_nhds hY)
  exact tendsto_nhds_unique hl (hr.congr (fun n=>(powerStage_pair_finite N hN p q hp hq hc b n x y).symm))

/-- One common family, with no independent choice of the infinity operator. -/
def powerFamily (b : Bool) (p : Exponent) : Op ℂ (L p) :=
  if hp : p.val≠⊤ then powerLimit N hN p hp b else
    by
      have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
      subst p
      exact powerLimitInf N hN b

@[simp] theorem powerFamily_finite (b : Bool) (p : Exponent) (hp : p.val≠⊤) :
    powerFamily N hN b p=powerLimit N hN p hp b := by simp [powerFamily,hp]
@[simp] theorem powerFamily_inf (b : Bool) : powerFamily N hN b infExp=powerLimitInf N hN b := by
  simp [powerFamily,infExp]
  rfl

theorem intoOne_powerFamily (b : Bool) (p : Exponent) (x : L p) :
    intoOne p (powerFamily N hN b p x)=powerLimit N hN oneExp h1 b (intoOne p x) := by
  by_cases hp : p.val≠⊤
  · rw [powerFamily_finite N hN b p hp]
    exact intoOne_powerLimit N hN p hp b x
  · have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
    subst p
    rw [powerFamily_inf]
    exact intoOne_powerLimitInf N hN b x

theorem powerFamily_compatible (b : Bool) : Compatible (powerFamily N hN b) := by
  intro p q x y hxy
  have he : intoOne p x=intoOne q y := Lp.ext ((intoOne_ae p x).trans (hxy.trans (intoOne_ae q y).symm))
  have hh : intoOne p (powerFamily N hN b p x)=intoOne q (powerFamily N hN b q y) := by
    rw [intoOne_powerFamily,intoOne_powerFamily,he]
  exact (intoOne_ae p _).symm.trans ((show ⇑(intoOne p (powerFamily N hN b p x))=ᵐ[lebesgue]
    ⇑(intoOne q (powerFamily N hN b q y)) by rw [hh]).trans (intoOne_ae q _))

def twoExp : Exponent := ⟨2,by norm_num⟩
def infToTwo (x : L infExp) : L twoExp := ⟨x.val,Lp.antitone (by change (2:ℝ≥0∞)≤⊤; exact le_top) x.property⟩
theorem infToTwo_ae (x : L infExp) : ⇑(infToTwo x)=ᵐ[lebesgue]⇑x := by rfl

/-- At infinity, use L² on a bounded raw test vector and extend ONLY the
L¹ input by norm density. There is no density assumption in L∞. -/
theorem powerFamily_pair_inf_one (b : Bool) (x : L infExp) (y : L oneExp) :
    pairing infExp oneExp (powerFamily N hN b infExp x) y=
      pairing infExp oneExp x (powerFamily N hN (!b) oneExp y) := by
  have hc : infExp.val⁻¹+oneExp.val⁻¹=1 := by norm_num [infExp,oneExp]
  have hclosed : IsClosed {z : L oneExp | pairing infExp oneExp (powerFamily N hN b infExp x) z=
      pairing infExp oneExp x (powerFamily N hN (!b) oneExp z)} := by
    apply isClosed_eq
    · exact (pairing_continuous _ _ hc).comp (continuous_const.prodMk continuous_id)
    · exact (pairing_continuous _ _ hc).comp (continuous_const.prodMk (powerFamily N hN (!b) oneExp).continuous)
  apply (rawTail_dense g oneExp h1 0).induction (P := fun z => pairing infExp oneExp (powerFamily N hN b infExp x) z=
      pairing infExp oneExp x (powerFamily N hN (!b) oneExp z)) _ hclosed
  intro z hz
  obtain ⟨k,v,rfl⟩ := Set.mem_iUnion.mp hz
  let u:=infToTwo x
  let w:=rawRealize g twoExp (0+k) v
  have hx : ⇑x=ᵐ[lebesgue]⇑u := (infToTwo_ae x).symm
  have hy : ⇑(rawRealize g oneExp (0+k) v)=ᵐ[lebesgue]⇑w := rawRealize_compatible g oneExp twoExp _ _
  have ha := powerFamily_compatible N hN b infExp twoExp x u hx
  have hb := powerFamily_compatible N hN (!b) oneExp twoExp _ w hy
  have ht : twoExp.val≠⊤ := by norm_num [twoExp]
  calc
    _ = pairing twoExp twoExp (powerFamily N hN b twoExp u) w := pairing_congr _ _ _ _ _ _ _ _ ha hy
    _ = pairing twoExp twoExp u (powerFamily N hN (!b) twoExp w) := by
      rw [powerFamily_finite N hN b twoExp ht,powerFamily_finite N hN (!b) twoExp ht]
      exact powerLimit_pair_finite N hN twoExp twoExp ht ht (by norm_num [twoExp]; rw [←two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]) b u w
    _ = _ := pairing_congr _ _ _ _ _ _ _ _ hx.symm hb.symm

theorem powerFamily_pair_one_inf (b : Bool) (x : L oneExp) (y : L infExp) :
    pairing oneExp infExp (powerFamily N hN b oneExp x) y=
      pairing oneExp infExp x (powerFamily N hN (!b) infExp y) := by
  have hc : oneExp.val⁻¹+infExp.val⁻¹=1 := by norm_num [infExp,oneExp]
  have hclosed : IsClosed {z : L oneExp | pairing oneExp infExp (powerFamily N hN b oneExp z) y=
      pairing oneExp infExp z (powerFamily N hN (!b) infExp y)} := by
    apply isClosed_eq
    · exact (pairing_continuous _ _ hc).comp ((powerFamily N hN b oneExp).continuous.prodMk continuous_const)
    · exact (pairing_continuous _ _ hc).comp (continuous_id.prodMk continuous_const)
  apply (rawTail_dense g oneExp h1 0).induction (P := fun z => pairing oneExp infExp (powerFamily N hN b oneExp z) y=
      pairing oneExp infExp z (powerFamily N hN (!b) infExp y)) _ hclosed
  intro z hz
  obtain ⟨k,v,rfl⟩ := Set.mem_iUnion.mp hz
  let u:=rawRealize g twoExp (0+k) v
  let w:=infToTwo y
  have hx : ⇑(rawRealize g oneExp (0+k) v)=ᵐ[lebesgue]⇑u := rawRealize_compatible g oneExp twoExp _ _
  have hy : ⇑y=ᵐ[lebesgue]⇑w := (infToTwo_ae y).symm
  have ha := powerFamily_compatible N hN b oneExp twoExp _ u hx
  have hb := powerFamily_compatible N hN (!b) infExp twoExp y w hy
  have ht : twoExp.val≠⊤ := by norm_num [twoExp]
  calc
    _ = pairing twoExp twoExp (powerFamily N hN b twoExp u) w := pairing_congr _ _ _ _ _ _ _ _ ha hy
    _ = pairing twoExp twoExp u (powerFamily N hN (!b) twoExp w) := by
      rw [powerFamily_finite N hN b twoExp ht,powerFamily_finite N hN (!b) twoExp ht]
      exact powerLimit_pair_finite N hN twoExp twoExp ht ht (by norm_num [twoExp]; rw [←two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]) b u w
    _ = _ := pairing_congr _ _ _ _ _ _ _ _ hx.symm hb.symm

/-- All conjugate exponents, including both ordered endpoint pairs. -/
theorem powerFamily_pair (b : Bool) (p q : Exponent) (hc : p.val⁻¹+q.val⁻¹=1)
    (x : L p) (y : L q) : pairing p q (powerFamily N hN b p x) y=
      pairing p q x (powerFamily N hN (!b) q y) := by
  by_cases hp : p.val=⊤
  · have he : p=infExp := Subtype.ext hp
    subst p
    have hq : q.val=1 := by
      have h : q.val⁻¹=1 := by simpa [infExp] using hc
      simpa using congrArg Inv.inv h
    have heq : q=oneExp := Subtype.ext hq
    subst q
    exact powerFamily_pair_inf_one N hN b x y
  · by_cases hq : q.val=⊤
    · have he : q=infExp := Subtype.ext hq
      subst q
      have h : p.val⁻¹=1 := by simpa [infExp] using hc
      have hep : p=oneExp := Subtype.ext (by simpa [oneExp] using congrArg Inv.inv h)
      subst p
      exact powerFamily_pair_one_inf N hN b x y
    · rw [powerFamily_finite N hN b p hp,powerFamily_finite N hN (!b) q hq]
      exact powerLimit_pair_finite N hN p q hp hq hc b x y

/-- Positivity, compatibility, bounds, quasinilpotence and actual integral
adjointness are all tied to the single recursive sequence. -/
def gradedCommonPair : CommonPositivePair where
  T:=powerFamily N hN false
  S:=powerFamily N hN true
  compatibleT:=powerFamily_compatible N hN false
  compatibleS:=powerFamily_compatible N hN true
  positiveT:=by
    intro p
    by_cases hp : p.val≠⊤
    · rw [powerFamily_finite N hN false p hp]; exact powerLimit_positive N hN p hp false
    · have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
      subst p; rw [powerFamily_inf]; exact powerLimitInf_positive N hN false
  positiveS:=by
    intro p
    by_cases hp : p.val≠⊤
    · rw [powerFamily_finite N hN true p hp]; exact powerLimit_positive N hN p hp true
    · have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
      subst p; rw [powerFamily_inf]; exact powerLimitInf_positive N hN true
  contractionT:=by
    intro p
    by_cases hp : p.val≠⊤
    · rw [powerFamily_finite N hN false p hp]; exact powerLimit_contract N hN p hp false
    · have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
      subst p; rw [powerFamily_inf]; exact powerLimitInf_contract N hN false
  contractionS:=by
    intro p
    by_cases hp : p.val≠⊤
    · rw [powerFamily_finite N hN true p hp]; exact powerLimit_contract N hN p hp true
    · have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
      subst p; rw [powerFamily_inf]; exact powerLimitInf_contract N hN true
  quasiNilT:=by
    intro p
    by_cases hp : p.val≠⊤
    · rw [powerFamily_finite N hN false p hp]; exact powerLimit_quasinilpotent N hN p hp false
    · have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
      subst p; rw [powerFamily_inf]; exact powerLimitInf_quasinilpotent N hN false
  quasiNilS:=by
    intro p
    by_cases hp : p.val≠⊤
    · rw [powerFamily_finite N hN true p hp]; exact powerLimit_quasinilpotent N hN p hp true
    · have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
      subst p; rw [powerFamily_inf]; exact powerLimitInf_quasinilpotent N hN true
  paired:=by
    intro p q hc x y
    exact powerFamily_pair N hN false p q hc x y

end Tower
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalTowerEndpoints.lean -/

/-! The same actual L¹ limit defines the L∞ restriction. The endpoints converge in operator norm; no L∞ step-function norm density is used. Uncompiled source. -/
noncomputable section
open MeasureTheory Filter Polynomial Classical
open scoped Matrix BigOperators ComplexOrder Topology ENNReal
namespace PositiveInvariantSubspace.LJW

variable (B : ℕ→ℝ) (hB : ∀ j,1≤ B j)

/-- The common L¹ operator and all its finite-p realizations agree on the
entire finite-p domain. Both directions use the same finite matrices. -/
theorem intoOne_formalLimit (p : Exponent) (hp : p.val≠⊤) (b : Bool) (x : L p) :
    intoOne p (formalLimit B hB p hp b x)=
      formalLimit B hB oneExp (by norm_num [oneExp]) b (intoOne p x) := by
  have hself (y : L oneExp) : intoOne oneExp y=y := Lp.ext (intoOne_ae oneExp y)
  rw [← hself (formalLimit B hB oneExp (by norm_num [oneExp]) b (intoOne p x))]
  apply compatible_limits (intoOne p) (intoOne oneExp)
    (formalStageOp B hB p hp b) (formalStageOp B hB oneExp (by norm_num [oneExp]) b)
    (formalLimit B hB p hp b) (formalLimit B hB oneExp (by norm_num [oneExp]) b)
    (formalLimit_tendsto B hB p hp b) (formalLimit_tendsto B hB oneExp (by norm_num [oneExp]) b) x (intoOne p x)
  intro n
  have he := intoOne_rawHat (powerCellLayout 1 zero_lt_one) p hp n (formalStageMatrix B hB b n) x
  rw [hself]
  exact he

/-- Compatibility at any two finite exponents, including non-reflexive p=1. -/
theorem formalLimit_compatible_finite (p q : Exponent) (hp : p.val≠⊤) (hq : q.val≠⊤)
    (b : Bool) (x : L p) (y : L q) (hxy : ⇑x=ᵐ[lebesgue] ⇑y) :
    ⇑(formalLimit B hB p hp b x)=ᵐ[lebesgue] ⇑(formalLimit B hB q hq b y) := by
  have h : intoOne p x=intoOne q y := Lp.ext ((intoOne_ae p x).trans (hxy.trans (intoOne_ae q y).symm))
  have he : intoOne p (formalLimit B hB p hp b x)=intoOne q (formalLimit B hB q hq b y) := by
    rw [intoOne_formalLimit,intoOne_formalLimit,h]
  exact (intoOne_ae p _).symm.trans ((show ⇑(intoOne p (formalLimit B hB p hp b x))=ᵐ[lebesgue]
    ⇑(intoOne q (formalLimit B hB q hq b y)) by rw [he]).trans (intoOne_ae q _))

local notation "g" => powerCellLayout 1 zero_lt_one
local notation "s" => formalNodes B hB
local notation "h1" => oneExp_finite

/-- The infinity limit and stages are restrictions of their L¹ counterparts. -/
def formalLimitInf (b : Bool) : Op ℂ (L infExp) :=
  infRestriction (formalLimit B hB oneExp h1 b) 1 zero_le_one (by
    intro C hC x hx
    simpa only [one_mul] using formalLimit_essential_bound B hB oneExp h1 b C hC x hx)

def formalStageInf (b : Bool) (n : ℕ) : Op ℂ (L infExp) :=
  infRestriction (formalStageOp B hB oneExp h1 b n) (s n).M (formalStage_bound B hB b n).1
    (fun C hC x hx => rawHat_essential_bound g oneExp h1 n _ (s n).M C (formalStage_bound B hB b n) hC x hx)

theorem intoOne_formalLimitInf (b : Bool) (x : L infExp) :
    intoOne infExp (formalLimitInf B hB b x)=formalLimit B hB oneExp h1 b (intoOne infExp x) :=
  intoOne_infRestriction _ _ _ _ x

theorem intoOne_formalStageInf (b : Bool) (n : ℕ) (x : L infExp) :
    intoOne infExp (formalStageInf B hB b n x)=formalStageOp B hB oneExp h1 b n (intoOne infExp x) :=
  intoOne_infRestriction _ _ _ _ x

theorem formalLimitInf_contract (b : Bool) : ‖formalLimitInf B hB b‖≤1 := infRestriction_norm _ _ _ _

theorem formalStageInf_contract (b : Bool) (n : ℕ) : ‖formalStageInf B hB b n‖≤1 :=
  (infRestriction_norm _ _ _ _).trans (s n).strict.le

theorem formalLimitInf_positive (b : Bool) : LatticePositiveAt infExp (formalLimitInf B hB b) := by
  intro x hx
  have h : ∀ᵐ z ∂lebesgue,0≤ intoOne infExp x z := by
    filter_upwards [hx,intoOne_ae infExp x] with z hz he
    simpa only [he] using hz
  filter_upwards [formalLimit_positive B hB oneExp h1 b _ h,
    intoOne_ae infExp (formalLimitInf B hB b x)] with z hz he
  rw [intoOne_formalLimitInf] at he
  rwa [←he]

theorem formalStageInf_step (b : Bool) (n : ℕ) :
    ‖formalStageInf B hB b (n+1)-formalStageInf B hB b n‖≤(s (n+1)).delta := by
  apply infIntertwined_norm (formalStageOp B hB oneExp h1 b (n+1)-formalStageOp B hB oneExp h1 b n)
  · intro x
    rw [ContinuousLinearMap.sub_apply,map_sub,intoOne_formalStageInf,intoOne_formalStageInf,ContinuousLinearMap.sub_apply]
  · exact (formalStage_close B hB b n).1
  · intro C hC x hx
    have he : formalStageOp B hB oneExp h1 b (n+1)-formalStageOp B hB oneExp h1 b n=
        rawHat g oneExp h1 (n+1) (formalStageMatrix B hB b (n+1)-rawAlpha g n (formalStageMatrix B hB b n)) := by
      unfold formalStageOp
      rw [rawHat_sub,rawHat_shift]
    rw [he]
    exact rawHat_essential_bound g oneExp h1 (n+1) _ _ C (formalStage_close B hB b n) hC x hx

theorem formalStageInf_cauchy (b : Bool) : CauchySeq (formalStageInf B hB b) := by
  apply cauchySeq_of_le_geometric (1/2) (s 1).delta (by norm_num)
  intro n
  rw [dist_comm,dist_eq_norm]
  exact (formalStageInf_step B hB b n).trans (by
    have h := formalNodes_delta_decay B hB 1 n
    rw [Nat.add_comm 1 n] at h
    simpa [dyadic] using h)

/-- Uniform operator norm convergence at infinity, identified through the
continuous injection into L¹, not by an erroneous L∞ step-density lemma. -/
theorem formalLimitInf_tendsto (b : Bool) :
    Tendsto (formalStageInf B hB b) atTop (𝓝 (formalLimitInf B hB b)) := by
  obtain ⟨U,hU⟩ := cauchySeq_tendsto_of_complete (formalStageInf_cauchy B hB b)
  suffices he : U=formalLimitInf B hB b by rwa [←he]
  ext x : 1
  apply intoOne_injective infExp
  rw [intoOne_formalLimitInf]
  have hleft := ((intoOne infExp).continuous.continuousAt.tendsto.comp
    ((ContinuousLinearMap.apply ℂ (L infExp) x).continuous.continuousAt.tendsto.comp hU))
  have hright := (ContinuousLinearMap.apply ℂ (L oneExp) (intoOne infExp x)).continuous.continuousAt.tendsto.comp
    (formalLimit_tendsto B hB oneExp h1 b)
  apply tendsto_nhds_unique hleft
  apply hright.congr
  intro n
  exact (intoOne_formalStageInf B hB b n x).symm

theorem formalStageInf_nil (b : Bool) (n : ℕ) : (formalStageInf B hB b n)^((g).d n)=0 := by
  ext x : 1
  apply intoOne_injective infExp
  rw [intoOne_intertwine_pow _ _ (intoOne_formalStageInf B hB b n),formalStageOp_nil B hB oneExp h1 b n]
  simp

theorem formalLimitInf_tail (b : Bool) (n : ℕ) :
    ‖formalLimitInf B hB b-formalStageInf B hB b n‖≤2*(s (n+1)).delta := by
  have hh : Tendsto (fun k : ℕ=> formalStageInf B hB b (n+k)) atTop (𝓝 (formalLimitInf B hB b)) := by
    have hs : Tendsto (fun k : ℕ=> n+k) atTop atTop := by simpa [Nat.add_comm] using tendsto_add_atTop_nat n
    exact (formalLimitInf_tendsto B hB b).comp hs
  have bound (k : ℕ) : dist (formalStageInf B hB b (n+k)) (formalStageInf B hB b (n+k+1))
      ≤(s (n+1)).delta*(1/2:ℝ)^k := by
    rw [dist_comm,dist_eq_norm]
    exact (formalStageInf_step B hB b (n+k)).trans (by
      rw [show n+k+1 = n+1+k by omega]
      simpa [dyadic] using formalNodes_delta_decay B hB (n+1) k)
  have h := dist_le_of_le_geometric_of_tendsto₀ (1/2) _ (by norm_num) bound hh
  norm_num [dist_comm,dist_eq_norm,div_eq_mul_inv,mul_comm] at h ⊢
  exact h

theorem formalLimitInf_power_rate (b : Bool) (n : ℕ) :
    ‖(formalLimitInf B hB b)^((g).d n)‖≤ dyadic ((n+1)*(g).d n) := by
  have he := contraction_power_difference (formalLimitInf B hB b) (formalStageInf B hB b n)
    (formalLimitInf_contract B hB b) (formalStageInf_contract B hB b n) ((g).d n)
  rw [formalStageInf_nil B hB b n,sub_zero] at he
  calc
    _ ≤ ((g).d n:ℝ)*‖formalLimitInf B hB b-formalStageInf B hB b n‖ := he
    _ ≤ ((g).d n:ℝ)*(2*(s (n+1)).delta) := mul_le_mul_of_nonneg_left (formalLimitInf_tail B hB b n) (by positivity)
    _ = 2*((g).d n:ℝ)*(s (n+1)).delta := by ring
    _ ≤ _ := (formalNodes_budget B hB n).2.1

theorem formalLimitInf_quasinilpotent (b : Bool) : spectralRadius ℂ (formalLimitInf B hB b)=0 := by
  let T := formalLimitInf B hB b
  have bound (n : ℕ) : spectralRadius ℂ T≤ ENNReal.ofReal (dyadic (n+1)) := by
    have hd : 0< (g).d n := (powerDimSeq 1 zero_lt_one n).property.1
    apply (ENNReal.rpow_le_rpow_iff (show 0<((g).d n:ℝ) by exact_mod_cast hd)).mp
    rw [ENNReal.rpow_natCast,ENNReal.rpow_natCast,←ENNReal.ofReal_pow (by unfold dyadic; positivity)]
    calc
      spectralRadius ℂ T^((g).d n) ≤ spectralRadius ℂ (T^((g).d n)) := spectrum.spectralRadius_pow_le _ _ hd.ne'
      _ ≤ _ := spectralRadius_le_nnnorm _
      _ = ENNReal.ofReal ‖T^((g).d n)‖ := ENNReal.ofReal_coe_nnreal.symm
      _ ≤ ENNReal.ofReal (dyadic (n+1)^((g).d n)) := by
        apply ENNReal.ofReal_le_ofReal
        simpa [T,dyadic,pow_mul] using formalLimitInf_power_rate B hB b n
  have hz : Tendsto (fun n=> dyadic (n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  exact le_antisymm (by simpa using ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto 0).comp hz) bound) bot_le

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: GradedClosure.lean -/

/-! Final assembly of the graded-powers assertion. The weak-star statement
at infinity is deduced from the ordinary L¹ cyclicity of the actual paired
operator, not from norm-cyclicity at infinity. Uncompiled proof source. -/
noncomputable section
open MeasureTheory Filter Polynomial Classical
open scoped ENNReal Topology BigOperators
namespace PositiveInvariantSubspace.LJW

/-- Finite sums of the genuine integral pairing. -/
theorem pairing_sum_left {ι : Type*} (p q : Exponent) (h : p.val⁻¹+q.val⁻¹=1)
    (J : Finset ι) (x : ι→ L p) (y : L q) :
    pairing p q (∑ j∈J,x j) y=∑ j∈J,pairing p q (x j) y := by
  classical
  induction J using Finset.induction_on with
  | empty=>simp [pairing_zero_left]
  | @insert i J hi ih=>rw [Finset.sum_insert hi,pairing_add_left p q h,ih,Finset.sum_insert hi]

theorem pairing_sum_right {ι : Type*} (p q : Exponent) (h : p.val⁻¹+q.val⁻¹=1)
    (J : Finset ι) (x : L p) (y : ι→ L q) :
    pairing p q x (∑ j∈J,y j)=∑ j∈J,pairing p q x (y j) := by
  classical
  induction J using Finset.induction_on with
  | empty=>simp [pairing_zero_right]
  | @insert i J hi ih=>rw [Finset.sum_insert hi,pairing_add_right p q h,ih,Finset.sum_insert hi]

/-- Powers preserve pairedness on the two actual conjugate-exponent spaces. -/
theorem pairing_pow (p q : Exponent) (A : Op ℂ (L p)) (B : Op ℂ (L q))
    (hAB : ∀ x y,pairing p q (A x) y=pairing p q x (B y)) (k : ℕ) (x : L p) (y : L q) :
    pairing p q ((A^k) x) y=pairing p q x ((B^k) y) := by
  induction k generalizing x y with
  | zero=>simp
  | succ k ih=>
    calc
      pairing p q ((A^(k+1)) x) y = pairing p q (A ((A^k) x)) y := by rw [pow_succ',ContinuousLinearMap.mul_apply]
      _ = pairing p q ((A^k) x) (B y) := hAB _ _
      _ = pairing p q x ((B^k) (B y)) := ih _ _
      _ = pairing p q x ((B^(k+1)) y) := by rw [pow_succ,ContinuousLinearMap.mul_apply]

/-- Evaluate a polynomial by its actual finite support. -/
theorem aeval_support_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Op ℂ E) (f : ℂ[X]) : aeval A f=∑ j∈f.support,f.coeff j • A^j := by
  conv_lhs=>rw [f.as_sum_support_C_mul_X_pow]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Conjugating all coefficients of the polynomial on the first operator
transfers the polynomial unchanged to the second in the integral pairing. -/
theorem pairing_conjugate_eval (p q : Exponent) (hc : p.val⁻¹+q.val⁻¹=1)
    (A : Op ℂ (L p)) (B : Op ℂ (L q))
    (hAB : ∀ x y,pairing p q (A x) y=pairing p q x (B y))
    (f : ℂ[X]) (x : L p) (y : L q) :
    pairing p q ((aeval A (conjugatePoly f)) x) y=pairing p q x ((aeval B f) y) := by
  rw [aeval_support_smul A,aeval_support_smul B,conjugatePoly_support]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  rw [pairing_sum_left p q hc,pairing_sum_right p q hc]
  apply Finset.sum_congr rfl
  intro j _
  rw [conjugatePoly_coeff,pairing_smul_left,pairing_smul_right,pairing_pow p q A B hAB j]

/-- The L∞/L¹ pairing separates each nonzero bounded function, even when
restricted to its own support sector: test against its L¹ realization. -/
theorem infinity_self_pair_nonzero (f : L infExp) (hf : f≠0) :
    pairing infExp oneExp f (intoOne infExp f)≠0 := by
  intro hz
  have hi := pairing_integrable infExp oneExp (by norm_num [oneExp,infExp]) f (intoOne infExp f)
  have hreal : Integrable (fun z=>(f z*star (intoOne infExp f z)).re) lebesgue := hi.re
  have he : (fun z=>(f z*star (intoOne infExp f z)).re)=ᵐ[lebesgue] fun z=>‖f z‖^2 := by
    filter_upwards [intoOne_ae infExp f] with z hz
    rw [hz,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  have hsq : Integrable (fun z=>‖f z‖^2) lebesgue := hreal.congr he
  have hzre : (∫ z,(f z*star (intoOne infExp f z)).re ∂lebesgue)=0 := by
    change (∫ z,Complex.reCLM (f z*star (intoOne infExp f z)) ∂lebesgue)=0
    rw [Complex.reCLM.integral_comp_comm hi]
    change (pairing infExp oneExp f (intoOne infExp f)).re=0
    rw [hz,Complex.zero_re]
  have hzsq : (∫ z,‖f z‖^2 ∂lebesgue)=0 := (integral_congr_ae he).symm.trans hzre
  have hae : (fun z=>‖f z‖^2)=ᵐ[lebesgue]0 :=
    (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun z=>sq_nonneg _) hsq).mp hzsq
  apply hf
  apply Lp.ext
  filter_upwards [hae,Lp.coeFn_zero ℂ infExp.val lebesgue] with z hz h0
  rw [h0]
  have hn : ‖f z‖=0 := by simpa using hz
  exact norm_eq_zero.mp hn

section Closure
variable (N : ℕ) (hN : 0<N)
local notation "h1" => oneExp_finite

/-- Support transport for every exponent uses finite-p transport and, at
infinity, the injective inclusion into L¹. -/
theorem powerFamily_grade_shift (p : Exponent) (b : Bool) (d r : ℕ) (hd : d∣N)
    (x : L p) (hx : SupportedOn p (sector (stableLabel N hN) d r) x) :
    SupportedOn p (sector (stableLabel N hN) d ((r+directionGrade N b)%d)) (powerFamily N hN b p x) := by
  by_cases hp : p.val≠⊤
  · rw [powerFamily_finite N hN b p hp]
    exact powerLimit_grade_shift N hN p hp b d r hd x hx
  · have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
    subst p
    let u:=intoOne infExp x
    have hu : SupportedOn oneExp (sector (stableLabel N hN) d r) u :=
      (supportedOn_congr infExp oneExp _ x u (intoOne_ae infExp x).symm).mp hx
    have hv := powerLimit_grade_shift N hN oneExp h1 b d r hd u hu
    apply (supportedOn_congr oneExp infExp _ _ _ ?_).mp hv
    rw [←intoOne_powerFamily N hN b infExp x]
    exact intoOne_ae infExp _

theorem powerFamily_sector_invariant (p : Exponent) (b : Bool) (d r k : ℕ)
    (hd : d∣N) (hdk : d∣k) (hr : r<d) (x : L p)
    (hx : SupportedOn p (sector (stableLabel N hN) d r) x) :
    SupportedOn p (sector (stableLabel N hN) d r) (((powerFamily N hN b p)^k) x) := by
  by_cases hp : p.val≠⊤
  · rw [powerFamily_finite N hN b p hp]
    exact powerLimit_sector_invariant N hN p hp b d r k hd hdk hr x hx
  · have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
    subst p
    let u:=intoOne infExp x
    have hu : SupportedOn oneExp (sector (stableLabel N hN) d r) u :=
      (supportedOn_congr infExp oneExp _ x u (intoOne_ae infExp x).symm).mp hx
    have hv := powerLimit_sector_invariant N hN oneExp h1 b d r k hd hdk hr u hu
    apply (supportedOn_congr oneExp infExp _ _ _ ?_).mp hv
    rw [←intoOne_intertwine_pow _ _ (intoOne_powerFamily N hN b infExp) k x]
    exact intoOne_ae infExp _

/-- Weak-star transitivity on each actual invariant support sector.
The proof uses only the already constructed opposite L¹ operator and the
nondegenerate integral pairing. -/
theorem powerFamily_sector_weakStar (b : Bool) (k r : ℕ) (hk : 0<k)
    (hr : r<Nat.gcd N k) :
    SectorWeakStar (sector (stableLabel N hN) (Nat.gcd N k) r) ((powerFamily N hN b infExp)^k) := by
  let d:=Nat.gcd N k
  let U:=sector (stableLabel N hN) d r
  let A:=(powerFamily N hN b infExp)^k
  let B:=(powerFamily N hN (!b) oneExp)^k
  have hAB (x : L infExp) (y : L oneExp) : pairing infExp oneExp (A x) y=pairing infExp oneExp x (B y) :=
    pairing_pow infExp oneExp _ _ (powerFamily_pair N hN b infExp oneExp (by norm_num [infExp,oneExp])) k x y
  refine ⟨?_,?_⟩
  · intro x hx
    exact powerFamily_sector_invariant N hN infExp b d r k (Nat.gcd_dvd_left N k) (Nat.gcd_dvd_right N k) hr x hx
  · intro x y hx hy hxs hys
    by_contra hnone
    push_neg at hnone
    have hzero (f : ℂ[X]) : pairing infExp oneExp x ((aeval B f) y)=0 := by
      rw [←pairing_conjugate_eval infExp oneExp (by norm_num [infExp,oneExp]) A B hAB f x y]
      exact hnone (conjugatePoly f)
    have hclosed : IsClosed {z : L oneExp | pairing infExp oneExp x z=0} :=
      isClosed_eq ((pairing_continuous infExp oneExp (by norm_num [infExp,oneExp])).comp
        (continuous_const.prodMk continuous_id)) continuous_const
    have hcyc : SectorCyclic oneExp U B := by
      dsimp only [B,U,d]
      rw [powerFamily_finite N hN (!b) oneExp h1]
      exact powerLimit_sector_cyclic N hN oneExp h1 (!b) k r hk hr
    have htest : SupportedOn oneExp U (intoOne infExp x) :=
      (supportedOn_congr infExp oneExp _ _ _ (intoOne_ae infExp x).symm).mp hxs
    have hm := hcyc.2 y (intoOne infExp x) hy hys htest
    have hsub : orbit B y⊆{z : L oneExp | pairing infExp oneExp x z=0} := by
      rintro z ⟨f,rfl⟩
      exact hzero f
    exact infinity_self_pair_nonzero x hx (closure_minimal hsub hclosed hm)

theorem label_eq_sector (r : ℕ) : {x | stableLabel N hN x=r}=sector (stableLabel N hN) N r := by
  ext x
  change stableLabel N hN x=r↔stableLabel N hN x%N=r
  rw [Nat.mod_eq_of_lt (stableLabel_lt N hN x)]

/-- Full source-level assembly of the original graded-powers target. This
proof is uncompiled and is not a claim of a completed kernel check. -/
theorem common_graded_powers : CommonGradedPowersTarget := by
  intro N hN
  let F:=gradedCommonPair N hN
  let label:=stableLabel N hN
  refine ⟨F,label,.of_forall (stableLabel_lt N hN),?_,stableLabel_positive_measure N hN,?_,?_,?_⟩
  · intro i
    exact (measurableSet_singleton i).preimage (stableLabel_measurable N hN)
  · intro p i x hi hx
    dsimp only [F,label] at hx ⊢
    rw [label_eq_sector N hN i] at hx
    constructor
    · change SupportedOn p {x | stableLabel N hN x=(i+1)%N} (powerFamily N hN false p x)
      rw [label_eq_sector]
      exact powerFamily_grade_shift N hN p false N i (dvd_refl N) x hx
    · change SupportedOn p {x | stableLabel N hN x=(i+N-1)%N} (powerFamily N hN true p x)
      rw [label_eq_sector,show i+N-1=i+(N-1) by omega]
      exact powerFamily_grade_shift N hN p true N i (dvd_refl N) x hx
  · intro p hp k hk
    change (TransitiveAt p ((powerFamily N hN false p)^k)↔Nat.Coprime k N) ∧
      (TransitiveAt p ((powerFamily N hN true p)^k)↔Nat.Coprime k N) ∧
      ∀ r, r<Nat.gcd k N → SectorCyclic p (sector label (Nat.gcd k N) r) ((powerFamily N hN false p)^k) ∧
        SectorCyclic p (sector label (Nat.gcd k N) r) ((powerFamily N hN true p)^k)
    rw [powerFamily_finite N hN false p hp,powerFamily_finite N hN true p hp]
    refine ⟨powerLimit_transitive_iff_coprime N hN p hp false k hk,
      powerLimit_transitive_iff_coprime N hN p hp true k hk,?_⟩
    intro r hr
    have hr' : r<Nat.gcd N k := by simpa [Nat.gcd_comm] using hr
    rw [Nat.gcd_comm k N]
    exact ⟨powerLimit_sector_cyclic N hN p hp false k r hk hr',powerLimit_sector_cyclic N hN p hp true k r hk hr'⟩
  · intro k hk r hr
    have hr' : r<Nat.gcd N k := by simpa [Nat.gcd_comm] using hr
    rw [Nat.gcd_comm k N]
    exact ⟨powerFamily_sector_weakStar N hN false k r hk hr',powerFamily_sector_weakStar N hN true k r hk hr'⟩

end Closure
end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalTowerFamily.lean -/

/-! Both directions and all exponents are restrictions of the new, single sequence. The real integral pairing identities are proved at finite stages and passed to the limit. Uncompiled source. -/
noncomputable section
open MeasureTheory Filter Polynomial Classical
open scoped Matrix BigOperators ComplexOrder Topology ENNReal
namespace PositiveInvariantSubspace.LJW

variable (B : ℕ→ℝ) (hB : ∀ j,1≤ B j)
local notation "g" => powerCellLayout 1 zero_lt_one
local notation "h1" => oneExp_finite

theorem formalStageMatrix_adjoint (b : Bool) (n : ℕ) :
    rawAdjoint (cellWeight g n) (formalStageMatrix B hB b n)=formalStageMatrix B hB (!b) n := by
  cases b
  · rfl
  · exact rawAdjoint_twice 1 zero_lt_one n _

/-- Pairing on the actual finite-p limits: approximate both inputs at a
common level and use continuity. In particular the two inputs are not
assumed to be supported on a common finite step level. -/
theorem formalStage_pair_finite (p q : Exponent) (hp : p.val≠⊤) (hq : q.val≠⊤)
    (hc : p.val⁻¹+q.val⁻¹=1) (b : Bool) (n : ℕ) (x : L p) (y : L q) :
    pairing p q (formalStageOp B hB p hp b n x) y=
      pairing p q x (formalStageOp B hB q hq (!b) n y) := by
  let X := fun k=> rawProjection g p hp (n+k) x
  let Y := fun k=> rawProjection g q hq (n+k) y
  have hs : Tendsto (fun k : ℕ=> n+k) atTop atTop := by simpa [Nat.add_comm] using tendsto_add_atTop_nat n
  have hX : Tendsto X atTop (𝓝 x) := (rawProjection_tendsto g p hp x).comp hs
  have hY : Tendsto Y atTop (𝓝 y) := (rawProjection_tendsto g q hq y).comp hs
  have he (k : ℕ) : pairing p q (formalStageOp B hB p hp b n (X k)) (Y k)=
      pairing p q (X k) (formalStageOp B hB q hq (!b) n (Y k)) := by
    dsimp only [X,Y]
    rw [projectionCoords_spec 1 zero_lt_one p hp (n+k) x,projectionCoords_spec 1 zero_lt_one q hq (n+k) y]
    unfold formalStageOp
    rw [←formalStageMatrix_adjoint B hB b n]
    exact rawHat_pair_step g p q hp hq n k _ _ _
  have hl := (pairing_continuous p q hc).continuousAt.tendsto.comp
    (((formalStageOp B hB p hp b n).continuous.continuousAt.tendsto.comp hX).prodMk_nhds hY)
  have hr := (pairing_continuous p q hc).continuousAt.tendsto.comp
    (hX.prodMk_nhds ((formalStageOp B hB q hq (!b) n).continuous.continuousAt.tendsto.comp hY))
  exact tendsto_nhds_unique hl (hr.congr (fun k=>(he k).symm))

theorem formalLimit_pair_finite (p q : Exponent) (hp : p.val≠⊤) (hq : q.val≠⊤)
    (hc : p.val⁻¹+q.val⁻¹=1) (b : Bool) (x : L p) (y : L q) :
    pairing p q (formalLimit B hB p hp b x) y=
      pairing p q x (formalLimit B hB q hq (!b) y) := by
  have hX := (ContinuousLinearMap.apply ℂ (L p) x).continuous.continuousAt.tendsto.comp (formalLimit_tendsto B hB p hp b)
  have hY := (ContinuousLinearMap.apply ℂ (L q) y).continuous.continuousAt.tendsto.comp (formalLimit_tendsto B hB q hq (!b))
  have hl := (pairing_continuous p q hc).continuousAt.tendsto.comp (hX.prodMk_nhds (tendsto_const_nhds (x:=y)))
  have hr := (pairing_continuous p q hc).continuousAt.tendsto.comp ((tendsto_const_nhds (x:=x)).prodMk_nhds hY)
  exact tendsto_nhds_unique hl (hr.congr (fun n=>(formalStage_pair_finite B hB p q hp hq hc b n x y).symm))

/-- One common family, with no independent choice of the infinity operator. -/
def formalFamily (b : Bool) (p : Exponent) : Op ℂ (L p) :=
  if hp : p.val≠⊤ then formalLimit B hB p hp b else
    by
      have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
      subst p
      exact formalLimitInf B hB b

@[simp] theorem formalFamily_finite (b : Bool) (p : Exponent) (hp : p.val≠⊤) :
    formalFamily B hB b p=formalLimit B hB p hp b := by simp [formalFamily,hp]
@[simp] theorem formalFamily_inf (b : Bool) : formalFamily B hB b infExp=formalLimitInf B hB b := by
  simp [formalFamily,infExp]
  rfl

theorem intoOne_formalFamily (b : Bool) (p : Exponent) (x : L p) :
    intoOne p (formalFamily B hB b p x)=formalLimit B hB oneExp h1 b (intoOne p x) := by
  by_cases hp : p.val≠⊤
  · rw [formalFamily_finite B hB b p hp]
    exact intoOne_formalLimit B hB p hp b x
  · have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
    subst p
    rw [formalFamily_inf]
    exact intoOne_formalLimitInf B hB b x

theorem formalFamily_compatible (b : Bool) : Compatible (formalFamily B hB b) := by
  intro p q x y hxy
  have he : intoOne p x=intoOne q y := Lp.ext ((intoOne_ae p x).trans (hxy.trans (intoOne_ae q y).symm))
  have hh : intoOne p (formalFamily B hB b p x)=intoOne q (formalFamily B hB b q y) := by
    rw [intoOne_formalFamily,intoOne_formalFamily,he]
  exact (intoOne_ae p _).symm.trans ((show ⇑(intoOne p (formalFamily B hB b p x))=ᵐ[lebesgue]
    ⇑(intoOne q (formalFamily B hB b q y)) by rw [hh]).trans (intoOne_ae q _))

theorem formalFamily_pair_inf_one (b : Bool) (x : L infExp) (y : L oneExp) :
    pairing infExp oneExp (formalFamily B hB b infExp x) y=
      pairing infExp oneExp x (formalFamily B hB (!b) oneExp y) := by
  have hc : infExp.val⁻¹+oneExp.val⁻¹=1 := by norm_num [infExp,oneExp]
  have hclosed : IsClosed {z : L oneExp | pairing infExp oneExp (formalFamily B hB b infExp x) z=
      pairing infExp oneExp x (formalFamily B hB (!b) oneExp z)} := by
    apply isClosed_eq
    · exact (pairing_continuous _ _ hc).comp (continuous_const.prodMk continuous_id)
    · exact (pairing_continuous _ _ hc).comp (continuous_const.prodMk (formalFamily B hB (!b) oneExp).continuous)
  apply (rawTail_dense g oneExp h1 0).induction (P := fun z => pairing infExp oneExp (formalFamily B hB b infExp x) z=
      pairing infExp oneExp x (formalFamily B hB (!b) oneExp z)) _ hclosed
  intro z hz
  obtain ⟨k,v,rfl⟩ := Set.mem_iUnion.mp hz
  let u:=infToTwo x
  let w:=rawRealize g twoExp (0+k) v
  have hx : ⇑x=ᵐ[lebesgue]⇑u := (infToTwo_ae x).symm
  have hy : ⇑(rawRealize g oneExp (0+k) v)=ᵐ[lebesgue]⇑w := rawRealize_compatible g oneExp twoExp _ _
  have ha := formalFamily_compatible B hB b infExp twoExp x u hx
  have hb := formalFamily_compatible B hB (!b) oneExp twoExp _ w hy
  have ht : twoExp.val≠⊤ := by norm_num [twoExp]
  calc
    _ = pairing twoExp twoExp (formalFamily B hB b twoExp u) w := pairing_congr _ _ _ _ _ _ _ _ ha hy
    _ = pairing twoExp twoExp u (formalFamily B hB (!b) twoExp w) := by
      rw [formalFamily_finite B hB b twoExp ht,formalFamily_finite B hB (!b) twoExp ht]
      exact formalLimit_pair_finite B hB twoExp twoExp ht ht (by norm_num [twoExp]; rw [←two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]) b u w
    _ = _ := pairing_congr _ _ _ _ _ _ _ _ hx.symm hb.symm

theorem formalFamily_pair_one_inf (b : Bool) (x : L oneExp) (y : L infExp) :
    pairing oneExp infExp (formalFamily B hB b oneExp x) y=
      pairing oneExp infExp x (formalFamily B hB (!b) infExp y) := by
  have hc : oneExp.val⁻¹+infExp.val⁻¹=1 := by norm_num [infExp,oneExp]
  have hclosed : IsClosed {z : L oneExp | pairing oneExp infExp (formalFamily B hB b oneExp z) y=
      pairing oneExp infExp z (formalFamily B hB (!b) infExp y)} := by
    apply isClosed_eq
    · exact (pairing_continuous _ _ hc).comp ((formalFamily B hB b oneExp).continuous.prodMk continuous_const)
    · exact (pairing_continuous _ _ hc).comp (continuous_id.prodMk continuous_const)
  apply (rawTail_dense g oneExp h1 0).induction (P := fun z => pairing oneExp infExp (formalFamily B hB b oneExp z) y=
      pairing oneExp infExp z (formalFamily B hB (!b) infExp y)) _ hclosed
  intro z hz
  obtain ⟨k,v,rfl⟩ := Set.mem_iUnion.mp hz
  let u:=rawRealize g twoExp (0+k) v
  let w:=infToTwo y
  have hx : ⇑(rawRealize g oneExp (0+k) v)=ᵐ[lebesgue]⇑u := rawRealize_compatible g oneExp twoExp _ _
  have hy : ⇑y=ᵐ[lebesgue]⇑w := (infToTwo_ae y).symm
  have ha := formalFamily_compatible B hB b oneExp twoExp _ u hx
  have hb := formalFamily_compatible B hB (!b) infExp twoExp y w hy
  have ht : twoExp.val≠⊤ := by norm_num [twoExp]
  calc
    _ = pairing twoExp twoExp (formalFamily B hB b twoExp u) w := pairing_congr _ _ _ _ _ _ _ _ ha hy
    _ = pairing twoExp twoExp u (formalFamily B hB (!b) twoExp w) := by
      rw [formalFamily_finite B hB b twoExp ht,formalFamily_finite B hB (!b) twoExp ht]
      exact formalLimit_pair_finite B hB twoExp twoExp ht ht (by norm_num [twoExp]; rw [←two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]) b u w
    _ = _ := pairing_congr _ _ _ _ _ _ _ _ hx.symm hb.symm

/-- All conjugate exponents, including both ordered endpoint pairs. -/
theorem formalFamily_pair (b : Bool) (p q : Exponent) (hc : p.val⁻¹+q.val⁻¹=1)
    (x : L p) (y : L q) : pairing p q (formalFamily B hB b p x) y=
      pairing p q x (formalFamily B hB (!b) q y) := by
  by_cases hp : p.val=⊤
  · have he : p=infExp := Subtype.ext hp
    subst p
    have hq : q.val=1 := by
      have h : q.val⁻¹=1 := by simpa [infExp] using hc
      simpa using congrArg Inv.inv h
    have heq : q=oneExp := Subtype.ext hq
    subst q
    exact formalFamily_pair_inf_one B hB b x y
  · by_cases hq : q.val=⊤
    · have he : q=infExp := Subtype.ext hq
      subst q
      have h : p.val⁻¹=1 := by simpa [infExp] using hc
      have hep : p=oneExp := Subtype.ext (by simpa [oneExp] using congrArg Inv.inv h)
      subst p
      exact formalFamily_pair_one_inf B hB b x y
    · rw [formalFamily_finite B hB b p hp,formalFamily_finite B hB (!b) q hq]
      exact formalLimit_pair_finite B hB p q hp hq hc b x y

/-- Positivity, compatibility, bounds, quasinilpotence and actual integral
adjointness are all tied to the single recursive sequence. -/
def formalCommonPair : CommonPositivePair where
  T:=formalFamily B hB false
  S:=formalFamily B hB true
  compatibleT:=formalFamily_compatible B hB false
  compatibleS:=formalFamily_compatible B hB true
  positiveT:=by
    intro p
    by_cases hp : p.val≠⊤
    · rw [formalFamily_finite B hB false p hp]; exact formalLimit_positive B hB p hp false
    · have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
      subst p; rw [formalFamily_inf]; exact formalLimitInf_positive B hB false
  positiveS:=by
    intro p
    by_cases hp : p.val≠⊤
    · rw [formalFamily_finite B hB true p hp]; exact formalLimit_positive B hB p hp true
    · have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
      subst p; rw [formalFamily_inf]; exact formalLimitInf_positive B hB true
  contractionT:=by
    intro p
    by_cases hp : p.val≠⊤
    · rw [formalFamily_finite B hB false p hp]; exact formalLimit_contract B hB p hp false
    · have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
      subst p; rw [formalFamily_inf]; exact formalLimitInf_contract B hB false
  contractionS:=by
    intro p
    by_cases hp : p.val≠⊤
    · rw [formalFamily_finite B hB true p hp]; exact formalLimit_contract B hB p hp true
    · have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
      subst p; rw [formalFamily_inf]; exact formalLimitInf_contract B hB true
  quasiNilT:=by
    intro p
    by_cases hp : p.val≠⊤
    · rw [formalFamily_finite B hB false p hp]; exact formalLimit_quasinilpotent B hB p hp false
    · have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
      subst p; rw [formalFamily_inf]; exact formalLimitInf_quasinilpotent B hB false
  quasiNilS:=by
    intro p
    by_cases hp : p.val≠⊤
    · rw [formalFamily_finite B hB true p hp]; exact formalLimit_quasinilpotent B hB p hp true
    · have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
      subst p; rw [formalFamily_inf]; exact formalLimitInf_quasinilpotent B hB true
  paired:=by
    intro p q hc x y
    exact formalFamily_pair B hB false p q hc x y

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalTowerEvaluation.lean -/

/-! Absolute evaluation of all envelope-controlled formal series on the
actual common pair, and the uniform polynomial-lift bound needed in the
fixed-window argument. No analytic radius of convergence is assumed.
Uncompiled proof-body source. -/
noncomputable section
open Polynomial MeasureTheory Filter Classical
open scoped BigOperators Matrix Topology ENNReal
namespace PositiveInvariantSubspace.LJW

section PolynomialBounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "End" => Op ℂ E

theorem op_pow_radius (A : End) (R : ℝ) (hR : 1≤ R) (hA : ‖A‖≤ R) (j : ℕ) : ‖A^j‖≤ R^j := by
  induction j with
  | zero => simpa only [pow_zero,ContinuousLinearMap.one_def] using
      (ContinuousLinearMap.norm_id_le (𝕜:=ℂ) (E:=E))
  | succ j ih =>
    rw [pow_succ,pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih hA (norm_nonneg _) (by positivity))

/-- Uniform perturbation bound at the larger radius, not just for contractions. -/
theorem op_pow_difference_radius (A B : End) (R : ℝ) (hR : 1≤ R)
    (hA : ‖A‖≤ R) (hB : ‖B‖≤ R) (j : ℕ) :
    ‖A^j-B^j‖≤((j:ℝ)*R^j)*‖A-B‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have he : A^(j+1)-B^(j+1)=(A^j-B^j)*A+B^j*(A-B) := by
      rw [pow_succ,pow_succ,sub_mul,mul_sub]; abel
    rw [he]
    have hRj : 0≤ R^j := pow_nonneg (zero_le_one.trans hR) _
    have hp : R^j≤ R^(j+1) := by rw [pow_succ]; exact le_mul_of_one_le_right hRj hR
    calc
      _ ≤ ‖(A^j-B^j)*A‖+‖B^j*(A-B)‖ := norm_add_le _ _
      _ ≤ ‖A^j-B^j‖*‖A‖+‖B^j‖*‖A-B‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ((j:ℝ)*R^j)*‖A-B‖*R+R^j*‖A-B‖ := by
        exact add_le_add (mul_le_mul ih hA (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (op_pow_radius B R hR hB j) (norm_nonneg _))
      _ ≤ ((j:ℝ)*R^j)*‖A-B‖*R+R^(j+1)*‖A-B‖ := by
        exact add_le_add_right (mul_le_mul_of_nonneg_right hp (norm_nonneg (A-B))) _
      _ = _ := by push_cast; rw [pow_succ]; ring

theorem norm_aeval_difference_radius (A B : End) (R : ℝ) (hR : 1≤ R)
    (hA : ‖A‖≤ R) (hB : ‖B‖≤ R) (q : ℂ[X]) :
    ‖aeval A q-aeval B q‖≤ formalPolyCost R q*‖A-B‖ := by
  rw [aeval_support_smul A,aeval_support_smul B,←Finset.sum_sub_distrib,formalPolyCost,Finset.sum_mul]
  calc
    _ ≤ ∑ i∈q.support,‖q.coeff i • A^i-q.coeff i • B^i‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [←smul_sub,norm_smul]
      calc
        _ ≤ ‖q.coeff i‖*(((i:ℝ)*R^i)*‖A-B‖) :=
          mul_le_mul_of_nonneg_left (op_pow_difference_radius A B R hR hA hB i) (norm_nonneg _)
        _ = _ := by ring

theorem norm_formalHead_bound (U : End) (hU : ‖U‖≤1) (a : ℕ→ℂ) (B : ℕ→ℝ)
    (C : ℝ) (hC : 0≤ C) (hB : ∀ j,0≤ B j) (ha : ∀ j,‖a j‖≤ C*B j) (d : ℕ) :
    ‖aeval U (formalHeadPoly a d)‖≤ C*formalNextWeight B d := by
  have he : aeval U (formalHeadPoly a d) = ∑ j ∈ Finset.range (d-1), a j • U^(j+1) := by
    simp [formalHeadPoly,Algebra.algebraMap_eq_smul_one]
  rw [he,formalNextWeight,Finset.mul_sum]
  calc
    _ ≤ ∑ j∈Finset.range (d-1),‖a j • U^(j+1)‖ := norm_sum_le _ _
    _ ≤ ∑ j∈Finset.range (d-1),C*B j := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (contraction_power_bound U hU _)).trans (ha j)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.sub_le d 1)) (fun j _ _=> mul_nonneg hC (hB j))
end PolynomialBounds

/-- Conjugation acts on the coefficient sequence, not on its index set. -/
def conjugateSeries (a : ℕ→ℂ) : ℕ→ℂ := fun j=> star (a j)

theorem conjugateSeries_twice (a : ℕ→ℂ) : conjugateSeries (conjugateSeries a)=a := by
  funext j; simp [conjugateSeries]

theorem conjugateSeries_normalized (a : ℕ→ℂ) (k : ℕ) (ha : NormalizedSeries a k) :
    NormalizedSeries (conjugateSeries a) k := by
  exact ⟨ha.1,by simp [conjugateSeries,ha.2.1],fun j hj=> by simp [conjugateSeries,ha.2.2 j hj]⟩

theorem conjugateSeries_bound (a : ℕ→ℂ) (B : ℕ→ℝ) (C : ℝ)
    (ha : ∀ j,‖a j‖≤ C*B j) : ∀ j,‖conjugateSeries a j‖≤ C*B j := by
  intro j; simpa only [conjugateSeries,norm_star] using ha j

theorem conjugateHeadPoly (a : ℕ→ℂ) (d : ℕ) :
    conjugatePoly (formalHeadPoly a d)=formalHeadPoly (conjugateSeries a) d := by
  apply Polynomial.ext
  intro j
  rw [conjugatePoly_coeff]
  cases j with
  | zero=> simp only [formalHeadPoly_const,star_zero]
  | succ j=>
    rw [formalHeadPoly_coeff_succ,formalHeadPoly_coeff_succ]
    by_cases h : j< d-1 <;> simp [h,conjugateSeries]

theorem formalPolyCost_conjugate (R : ℝ) (q : ℂ[X]) :
    formalPolyCost R (conjugatePoly q)=formalPolyCost R q := by
  unfold formalPolyCost
  rw [conjugatePoly_support]
  simp only [conjugatePoly_coeff,norm_star]

theorem formalQuotient_const {q : ℂ[X]} (hq : X^2∣q) : q.coeff 0=0 :=
  Polynomial.X_pow_dvd_iff.mp hq 0 (by norm_num)

/-- With a fixed forward jet the reverse finite observation is a polynomial
in the conjugated series of the weighted adjoint. -/
def directedSeries (b : Bool) (a : ℕ→ℂ) : ℕ→ℂ := if b then conjugateSeries a else a

theorem directedSeries_bound (b : Bool) (a : ℕ→ℂ) (B : ℕ→ℝ) (C : ℝ)
    (ha : ∀ j,‖a j‖≤ C*B j) : ∀ j,‖directedSeries b a j‖≤ C*B j := by
  cases b
  · exact ha
  · exact conjugateSeries_bound a B C ha

variable (B : ℕ→ℝ) (hB : ∀ j,1≤ B j)
local notation "g" => powerCellLayout 1 zero_lt_one
local notation "s" => formalNodes B hB
local notation "h1" => oneExp_finite

theorem formalLimit_envelope_tail (p : Exponent) (hp : p.val≠⊤) (b : Bool) (n j : ℕ)
    (hj : (g).d n≤ j+1) : B j*‖(formalLimit B hB p hp b)^(j+1)‖≤(s n).m*dyadic (j+3) :=
  formal_envelope_pointwise (formalLimit B hB p hp b) (formalStageOp B hB p hp b)
    (formalLimit_contract B hB p hp b) (formalStageOp_contract B hB p hp b)
    (g).d formalDim_ge (formalStageOp_nil B hB p hp b) (fun l=>(s l).delta) (fun l=>(s l).m) B
    (formalNodes_m_antitone B hB) (fun l=>(s l).m_pos.le) (fun l=> zero_le_one.trans (hB l))
    (fun l=>(s l).delta_pos.le) (formalLimit_tail B hB p hp b)
    (fun l=>(formalNodes_budget B hB l).2.2.2) n j hj

theorem formalLimitInf_envelope_tail (b : Bool) (n j : ℕ) (hj : (g).d n≤ j+1) :
    B j*‖(formalLimitInf B hB b)^(j+1)‖≤(s n).m*dyadic (j+3) :=
  formal_envelope_pointwise (formalLimitInf B hB b) (formalStageInf B hB b)
    (formalLimitInf_contract B hB b) (formalStageInf_contract B hB b)
    (g).d formalDim_ge (formalStageInf_nil B hB b) (fun l=>(s l).delta) (fun l=>(s l).m) B
    (formalNodes_m_antitone B hB) (fun l=>(s l).m_pos.le) (fun l=> zero_le_one.trans (hB l))
    (fun l=>(s l).delta_pos.le) (formalLimitInf_tail B hB b)
    (fun l=>(formalNodes_budget B hB l).2.2.2) n j hj

/-- Termwise common bound for every exponent, including the infinity endpoint. -/
theorem formalFamily_envelope (b : Bool) (p : Exponent) (j : ℕ) :
    B j*‖(formalFamily B hB b p)^(j+1)‖≤ dyadic (j+3) := by
  have hj : (g).d 0≤ j+1 := by rw [(g).d_zero]; omega
  have hm : (s 0).m*dyadic (j+3)≤ dyadic (j+3) :=
    mul_le_of_le_one_left (formalDyadic_pos _).le (s 0).m_le_one
  by_cases hp : p.val≠⊤
  · rw [formalFamily_finite B hB b p hp]
    exact (formalLimit_envelope_tail B hB p hp b 0 j hj).trans hm
  · have he : p=infExp := Subtype.ext (not_ne_iff.mp hp)
    subst p
    rw [formalFamily_inf]
    exact (formalLimitInf_envelope_tail B hB b 0 j hj).trans hm

theorem formalFamily_envelope_sum (b : Bool) :
    Summable (EnvelopeNorm (formalFamily B hB b) B) ∧
      (∑' j,EnvelopeNorm (formalFamily B hB b) B j)≤1/4 := by
  exact formal_endpoint_envelope B (fun j=>‖(formalFamily B hB b oneExp)^(j+1)‖)
    (fun j=>‖(formalFamily B hB b infExp)^(j+1)‖) (fun j=> zero_le_one.trans (hB j))
    (fun _=> norm_nonneg _) (fun _=> norm_nonneg _)
    (formalFamily_envelope B hB b oneExp) (formalFamily_envelope B hB b infExp)

theorem formalEval_abs_bound (b : Bool) (p : Exponent) (a : ℕ→ℂ) (C : ℝ)
    (hC : 0≤ C) (ha : ∀ j,‖a j‖≤ C*B j) :
    Summable (fun j=>‖a j • (formalFamily B hB b p)^(j+1)‖) ∧
      ‖EvalSeries p (formalFamily B hB b p) a‖≤ C/4 := by
  let F := fun j=> a j • (formalFamily B hB b p)^(j+1)
  have hmajor := formalMajorant_sum C
  have hle (j : ℕ) : ‖F j‖≤ C*dyadic (j+3) :=
    (dominated_term_bound (formalFamily B hB b p) B a C ha j).trans
      (mul_le_mul_of_nonneg_left (formalFamily_envelope B hB b p j) hC)
  have hs := hmajor.summable.of_nonneg_of_le (fun j=> norm_nonneg (F j)) hle
  refine ⟨hs,?_⟩
  change ‖∑' j,F j‖≤ C/4
  exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hle hmajor.summable).trans_eq hmajor.tsum_eq)

theorem formalEval_summable (b : Bool) (p : Exponent) (a : ℕ→ℂ) (ha : Dominated B a) :
    Summable (fun j=> a j • (formalFamily B hB b p)^(j+1)) := by
  obtain ⟨C,hC,hcap⟩ := ha
  have hmajor := (formalMajorant_sum C).summable
  apply Summable.of_norm_bounded hmajor
  intro j
  exact (dominated_term_bound (formalFamily B hB b p) B a C hcap j).trans
    (mul_le_mul_of_nonneg_left (formalFamily_envelope B hB b p j) hC)

theorem formalFiniteEval_approx (p : Exponent) (hp : p.val≠⊤) (b : Bool) (n : ℕ) (a : ℕ→ℂ)
    (ha : ∀ j,‖a j‖≤ formalCoeffCap n*B j) :
    ‖EvalSeries p (formalLimit B hB p hp b) a-
      aeval (formalStageOp B hB p hp b n) (formalHeadPoly a ((g).d n))‖≤ formalError B (s n) := by
  have hglobal (j : ℕ) : B j*‖(formalLimit B hB p hp b)^(j+1)‖≤ dyadic (j+3) := by
    rw [←formalFamily_finite B hB b p hp]
    exact formalFamily_envelope B hB b p j
  have he := formal_series_approx (formalLimit B hB p hp b) (formalStageOp B hB p hp b n)
    (formalLimit_contract B hB p hp b) (formalStageOp_contract B hB p hp b n)
    ((g).d n) (powerDimSeq 1 zero_lt_one n).property.1 (formalStageOp_nil B hB p hp b n) a B
    (formalCoeffCap n) (formalError B (s n)) (s n).m (2*(s (n+1)).delta)
    (formalCoeffCap_pos n).le (formalError_pos B (s n)) (s n).m_pos.le (mul_nonneg (by norm_num) (s (n+1)).delta_pos.le)
    (fun j=> zero_le_one.trans (hB j)) ha hglobal
    (fun j hj=> formalLimit_envelope_tail B hB p hp b n j hj) (formalLimit_tail B hB p hp b n)
    (by have h := (formalNodes_budget B hB n).2.2.1; nlinarith only [h,
      show formalCoeffCap n*formalHeadWeight B ((g).d n)*(2*(s (n+1)).delta)=
        2*formalCoeffCap n*formalHeadWeight B ((g).d n)*(s (n+1)).delta by ring])
    (s n).m_error
  exact he.2

/-- The finite patch witness is kept endpoint-norm one; only its final
polynomial is evaluated on the possibly noncontractive formal series. -/
theorem formalLimit_polynomial (p : Exponent) (hp : p.val≠⊤) (b : Bool)
    (n k : ℕ) (hk : 0< k) (hkn : k≤ n+1) (a : ℕ→ℂ) (ha : NormalizedSeries a k)
    (hcap : ∀ j,‖a j‖≤ formalCoeffCap n*B j) (A : RawMatrix g n)
    (hA : RawFormalBall (cellWeight g n) (s n).t (formalHeadPoly a ((g).d n)) A) :
    ∃ q : ℂ[X],‖rawHat g p hp n (if b then rawAdjoint (cellWeight g n) A else A)-
      aeval (EvalSeries p (formalLimit B hB p hp b) (directedSeries b a)) q‖≤ formalGamma B (s n) := by
  obtain ⟨q,hq,hqe,hcost⟩ := (s n).rep k hk hkn a ha hcap A hA
  let r := if b then conjugatePoly q else q
  let f := directedSeries b a
  let U := aeval (formalStageOp B hB p hp b n) (formalHeadPoly f ((g).d n))
  let V := EvalSeries p (formalLimit B hB p hp b) f
  have hf := directedSeries_bound b a B (formalCoeffCap n) hcap
  have hr : formalPolyCost (formalOpRadius B n) r≤(s n).cost := by
    cases b
    · exact hcost
    · simpa only [r,if_true,formalPolyCost_conjugate] using hcost
  have hhat : aeval U r=rawHat g p hp n (if b then rawAdjoint (cellWeight g n) A else A) := by
    cases b
    · change aeval (aeval (rawHat g p hp n (s n).t) (formalHeadPoly a ((g).d n))) q=rawHat g p hp n A
      rw [rawHat_polynomial g p hp n _ _ (formalHeadPoly_const a _),
        rawHat_polynomial g p hp n _ _ (formalQuotient_const hq),hqe]
    · change aeval (aeval (rawHat g p hp n (rawAdjoint (cellWeight g n) (s n).t))
        (formalHeadPoly (conjugateSeries a) ((g).d n))) (conjugatePoly q)=_
      rw [rawHat_polynomial g p hp n _ _ (formalHeadPoly_const _ _),
        rawHat_polynomial g p hp n _ _ (by rw [conjugatePoly_coeff,formalQuotient_const hq,star_zero]),
        ←conjugateHeadPoly,←rawAdjoint_aeval _ (cellWeight_pos g n),
        ←rawAdjoint_aeval _ (cellWeight_pos g n),hqe]
      rfl
  have hU : ‖U‖≤ formalOpRadius B n := by
    have h := norm_formalHead_bound (formalStageOp B hB p hp b n) (formalStageOp_contract B hB p hp b n)
      f B (formalCoeffCap n) (formalCoeffCap_pos n).le (fun j=> zero_le_one.trans (hB j)) hf ((g).d n)
    unfold formalOpRadius
    have hcap0 := (formalCoeffCap_pos n).le
    exact h.trans (by nlinarith only [hcap0])
  have hV : ‖V‖≤ formalOpRadius B n := by
    have h := (formalEval_abs_bound B hB b p f (formalCoeffCap n) (formalCoeffCap_pos n).le hf).2
    rw [formalFamily_finite B hB b p hp] at h
    unfold formalOpRadius
    have hb := formalNextWeight_nonneg B (fun j=> zero_le_one.trans (hB j)) ((g).d n)
    have hc := (formalCoeffCap_pos n).le
    exact h.trans (by nlinarith [mul_nonneg hc hb])
  have hdiff : ‖V-U‖≤ formalError B (s n) := formalFiniteEval_approx B hB p hp b n f hf
  refine ⟨r,?_⟩
  rw [←hhat,norm_sub_rev]
  calc
    _ ≤ formalPolyCost (formalOpRadius B n) r*‖V-U‖ :=
      norm_aeval_difference_radius V U _ (formalOpRadius_ge_one B (fun j=> zero_le_one.trans (hB j)) n) hV hU r
    _ ≤ (s n).cost*formalError B (s n) := mul_le_mul hr hdiff (norm_nonneg _) (s n).cost_pos.le
    _ ≤ formalGamma B (s n) := by
      have hc := (s n).cost_pos
      have he := formalError_pos B (s n)
      have h := (div_mul_cancel₀ (formalGamma B (s n)) (show (s n).cost+1≠0 by positivity))
      unfold formalError at he ⊢
      calc
        _ ≤ ((s n).cost+1)*(formalGamma B (s n)/((s n).cost+1)) :=
          mul_le_mul_of_nonneg_right (by linarith) he.le
        _ = _ := by rw [mul_comm]; exact h

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalTowerPatch.lean -/

/-! Actual nonlinear Split and Reach at every depth of the new tower. The
same full normalized coefficient sequence is used at every node. Different
leaf polynomials are permitted, and splitting errors are not multiplied by
the number of leaves. Uncompiled proof-body source. -/
noncomputable section
open Polynomial MeasureTheory Filter Classical
open scoped BigOperators Matrix ENNReal Topology
namespace PositiveInvariantSubspace.LJW

variable (B : ℕ→ℝ) (hB : ∀ j,1≤ B j)
local notation "g" => powerCellLayout 1 zero_lt_one
local notation "s" => formalNodes B hB
local notation "dup" => powerDup 1 zero_lt_one

def towerFormalBall (a : ℕ→ℂ) (n : ℕ) : Set (RawMatrix g n) :=
  {A | RawFormalBall (cellWeight g n) (s n).t (formalHeadPoly a ((g).d n)) A}

theorem towerFormalBall_zero (a : ℕ→ℂ) (n : ℕ) : (0 : RawMatrix g n)∈towerFormalBall B hB a n :=
  ⟨endpoint_zero _ 1 zero_le_one (fun i=>(cellWeight_pos g n i).le),0,dvd_zero _,by simp⟩

abbrev FormalTree (a : ℕ→ℂ) (base depth : ℕ) := PatchTree (towerFormalBall B hB a) base depth

theorem formalTree_bound {a : ℕ→ℂ} {base depth : ℕ} (T : FormalTree B hB a base depth) :
    EndpointBound (cellWeight g (base+depth)) (patchTarget dup T) 1 := by
  induction T with
  | leaf A hA=> exact hA.1
  | @fork d A C hA hC=> exact powerDup_bound 1 zero_lt_one (base+d) _ _ 1 hA hC

/-- The old fixed-margin summation uses only the new accumulator and the
geometric budget, never the exact formula of the finite polynomial. -/
theorem formalNodes_split_tail (n h : ℕ) :
    (∑ j∈Finset.range h,formalGamma B (s (n+j)))≤(s n).mu*(2*dyadic (n+4)) := by
  have hsum (r : ℕ) : (∑ j∈Finset.range r,dyadic j)≤2 := by
    have he (k : ℕ) : (∑ j∈Finset.range k,dyadic j)+2*dyadic k=2 := by
      induction k with
      | zero=> norm_num [dyadic]
      | succ k ih=>
        rw [Finset.sum_range_succ,show dyadic (k+1)=dyadic k/2 by simp [dyadic,pow_succ]; ring]
        linarith
    linarith [he r,(formalDyadic_pos r).le]
  calc
    _ ≤ ∑ j∈Finset.range h,(s n).mu*(dyadic (n+4)*dyadic j) := by
      apply Finset.sum_le_sum
      intro j _
      have hh := mul_le_mul_of_nonneg_left (formalNodes_margin_le B hB (show n≤ n+j by omega))
        (formalDyadic_pos (n+j+4)).le
      rw [show dyadic (n+j+4)=dyadic (n+4)*dyadic j by
        rw [show n+j+4=n+4+j by omega]; simp [dyadic,pow_add]] at hh
      unfold formalGamma
      rw [show dyadic (n+j+4) = dyadic (n+4)*dyadic j by rw [show n+j+4=n+4+j by omega]; simp [dyadic,pow_add]]
      simpa [mul_comm,mul_left_comm,mul_assoc] using hh
    _ = ((s n).mu*dyadic (n+4))*(∑ j∈Finset.range h,dyadic j) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left (hsum h) (mul_nonneg (s n).mu_pos.le (formalDyadic_pos (n+4)).le)
      linarith only [hh,show (s n).mu*dyadic (n+4)*2=(s n).mu*(2*dyadic (n+4)) by ring]

theorem formalGamma_tendsto : Tendsto (fun n=> formalGamma B (s n)) atTop (𝓝 0) := by
  have hinit : (s 0).mu=1 := (formalNodes_initial B hB).2.2.1
  have hbound (n : ℕ) : formalGamma B (s n)≤ dyadic (n+4) := by
    have hm := formalNodes_margin_le B hB (Nat.zero_le n)
    rw [hinit] at hm
    unfold formalGamma
    exact mul_le_of_le_one_right (formalDyadic_pos _).le hm
  have hlim : Tendsto (fun n=> dyadic (n+4)) atTop (𝓝 0) := by
    unfold dyadic
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num)).comp
      (by simpa [Nat.add_comm] using tendsto_add_atTop_nat 4)
  exact squeeze_zero (fun n=>(formalGamma_pos B (s n)).le) hbound hlim

/-- Multi-level Split for the actual finite nonlinear ideal balls. -/
theorem formalTree_exists {a : ℕ→ℂ} {k base depth : ℕ} (hk : 0< k) (hkb : k≤ base+1)
    (ha : NormalizedSeries a k) (hcap : ∀ j,‖a j‖≤ formalCoeffCap base*B j)
    (T : FormalTree B hB a base depth) :
    ∃ A∈towerFormalBall B hB a (base+depth),
      EndpointBound (cellWeight g (base+depth)) (A-patchTarget dup T)
        ((s base).mu*(2*dyadic (base+4))) := by
  have aux {d : ℕ} (P : FormalTree B hB a base d) :
      ∃ A∈towerFormalBall B hB a (base+d),
        EndpointBound (cellWeight g (base+d)) (A-patchTarget dup P)
          (∑ j∈Finset.range d,formalGamma B (s (base+j))) := by
    induction P with
    | leaf A hA=>
      refine ⟨A,hA,?_⟩
      simpa [patchTarget] using endpoint_zero (cellWeight g base) 0 le_rfl (fun i=>(cellWeight_pos g base i).le)
    | @fork d left right ihL ihR=>
      obtain ⟨A,hA,herrA⟩ := ihL
      obtain ⟨C,hC,herrC⟩ := ihR
      have hcap' := formalCap_bound_later B hB a (show base≤ base+d by omega) hcap
      obtain ⟨Z,hZ,herr⟩ := (formalNodes_follows B hB (base+d)).split k hk
        (stageK_dvd_of_le k (base+d) hk (by omega)) a ha hcap' A C hA hC
      rw [←powerDup_corners 1 zero_lt_one (base+d) A C] at herr
      have he := powerDup_bound 1 zero_lt_one (base+d) _ _ _ herrA herrC
      rw [←powerDup_diff 1 zero_lt_one (base+d)] at he
      have hh := endpoint_triangle (cellWeight g (base+d+1)) (fun i=>(cellWeight_pos g (base+d+1) i).le)
        Z (dup (base+d) A C) (dup (base+d) (patchTarget dup left) (patchTarget dup right)) _ _ herr he
      refine ⟨Z,hZ,?_⟩
      simpa only [patchTarget,Finset.sum_range_succ,add_comm (formalGamma B (s (base+d)))] using! hh
  obtain ⟨A,hA,herr⟩ := aux T
  exact ⟨A,hA,endpoint_mono (fun i=>(cellWeight_pos g (base+depth) i).le) herr
    (formalNodes_split_tail B hB base depth)⟩

/-- The geometric good-copy fraction is unchanged; it depends on the full
coordinate tests, not on the underlying matrix. Choose witnesses in the
new nonlinear balls, including the literal zero at bad leaves. -/
theorem formalReachTree_exists (a : ℕ→ℂ) (k j h : ℕ) (ha : NormalizedSeries a k)
    (hcap : ∀ i,‖a i‖≤ formalCoeffCap j*B i) (v u : RawVec g (j+1+h)) :
    ∃ T : FormalTree B hB a (j+1) h,
      (s (j+1)).mu*reachFraction 1 zero_lt_one k j h v u≤
        (rawPair (cellWeight g (j+1+h)) (patchTarget dup T *ᵥ v) u).re := by
  classical
  induction h with
  | zero=>
    by_cases ht : CopyPowerTest (K:=stageK j) 1 (stepLeft 1 zero_lt_one j) (stepRight 1 zero_lt_one j)
      (cellWeight g (j+1)) (nodeTestLower j) (nodeTestLower j)
      (nodeTestUpper j) (nodeTestUpper j) k v u
    · obtain ⟨A,hA,hpair⟩ := (formalNodes_follows B hB j).reach k a ha hcap v u ht
      exact ⟨.leaf A hA,by simpa [reachFraction,ht,patchTarget] using hpair⟩
    · exact ⟨.leaf 0 (towerFormalBall_zero B hB a (j+1)),by simp [reachFraction,ht,patchTarget,rawPair]⟩
  | succ h ih=>
    obtain ⟨L,hL⟩ := ih (rawChild 1 zero_lt_one (j+1+h) false v) (rawChild 1 zero_lt_one (j+1+h) false u)
    obtain ⟨R,hR⟩ := ih (rawChild 1 zero_lt_one (j+1+h) true v) (rawChild 1 zero_lt_one (j+1+h) true u)
    refine ⟨.fork L R,?_⟩
    erw [patchTarget,powerDup_pair]
    have hsum := add_le_add hL hR
    have hdiv := div_le_div_of_nonneg_right hsum (by norm_num : (0:ℝ)≤2)
    simp [reachFraction,Complex.div_re] at ⊢
    linarith only [hdiv]

/-- Weighted adjoint of an entire patch, with the same endpoint error. -/
def directedMatrix (b : Bool) (n : ℕ) (A : RawMatrix g n) : RawMatrix g n :=
  if b then rawAdjoint (cellWeight g n) A else A

theorem directedMatrix_bound (b : Bool) (n : ℕ) (A : RawMatrix g n) (C : ℝ)
    (hA : EndpointBound (cellWeight g n) A C) : EndpointBound (cellWeight g n) (directedMatrix b n A) C := by
  cases b
  · exact hA
  · exact rawAdjoint_bound _ (cellWeight_pos g n) A C hA

theorem directedMatrix_sub (b : Bool) (n : ℕ) (A C : RawMatrix g n) :
    directedMatrix b n (A-C)=directedMatrix b n A-directedMatrix b n C := by
  cases b
  · rfl
  · exact rawAdjoint_sub' _ A C

/-- Lift the actual split result, then use the new tail bound on its
polynomial in the evaluated series, in either direction. -/
theorem formalTree_limit_approx (p : Exponent) (hp : p.val≠⊤) (b : Bool)
    {a : ℕ→ℂ} {k base depth : ℕ} (hk : 0< k) (hkb : k≤ base+1) (ha : NormalizedSeries a k)
    (hcap : ∀ j,‖a j‖≤ formalCoeffCap base*B j) (T : FormalTree B hB a base depth) :
    ∃ (q : ℂ[X]) (U : Op ℂ (L p)),‖U‖≤1 ∧
      ‖rawHat g p hp (base+depth) (directedMatrix b (base+depth) (patchTarget dup T))-U‖≤(s base).mu*(2*dyadic (base+4)) ∧
      ‖U-aeval (EvalSeries p (formalLimit B hB p hp b) (directedSeries b a)) q‖≤ formalGamma B (s (base+depth)) := by
  obtain ⟨A,hA,herr⟩ := formalTree_exists B hB hk hkb ha hcap T
  have hcap' := formalCap_bound_later B hB a (show base≤ base+depth by omega) hcap
  obtain ⟨q,hq⟩ := formalLimit_polynomial B hB p hp b (base+depth) k hk (by omega) a ha hcap' A hA
  let U := rawHat g p hp (base+depth) (directedMatrix b (base+depth) A)
  refine ⟨q,U,rawHat_bound g p hp _ _ _ (directedMatrix_bound b _ _ _ hA.1),?_,hq⟩
  dsimp only [U]
  rw [norm_sub_rev,←rawHat_sub,←directedMatrix_sub]
  exact rawHat_bound g p hp _ _ _ (directedMatrix_bound b _ _ _ herr)

/-- A fixed positive mass bound for the geometric good fraction gives the
whole infinite window for the actual evaluated formal series. -/
theorem formalWindow_of_fraction (p : Exponent) (hp : p.val≠⊤) (b : Bool)
    (a : ℕ→ℂ) (k j : ℕ) (hk : 0< k) (hkj : k≤ j+1) (ha : NormalizedSeries a k)
    (hcap : ∀ i,‖a i‖≤ formalCoeffCap j*B i)
    (x : L p) (φ : L p→L[ℂ]ℂ) (ρ : ℝ) (hρ : 0<ρ)
    (hγ : 2*dyadic (j+1+4)≤ρ/4)
    (hfrac : ∀ h,ρ≤ reachFraction 1 zero_lt_one k j h
      (if b then rawDualCoeffs 1 zero_lt_one p (j+1+h) φ else projectionCoords 1 zero_lt_one p hp (j+1+h) x)
      (if b then projectionCoords 1 zero_lt_one p hp (j+1+h) x else rawDualCoeffs 1 zero_lt_one p (j+1+h) φ)) :
    FixedReachWindow (EvalSeries p (formalLimit B hB p hp b) (directedSeries b a))
      (rawProjection g p hp) (fun n=> formalGamma B (s n)) x φ := by
  refine ⟨j+1,(s (j+1)).mu*ρ,mul_pos (s (j+1)).mu_pos hρ,?_⟩
  intro l hl
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le hl
  let v := projectionCoords 1 zero_lt_one p hp (j+1+h) x
  let u := rawDualCoeffs 1 zero_lt_one p (j+1+h) φ
  obtain ⟨T,hT⟩ := formalReachTree_exists B hB a k j h ha hcap (if b then u else v) (if b then v else u)
  have hcap' := formalCap_bound_later B hB a (show j≤ j+1 by omega) hcap
  obtain ⟨q,U,hU,he,hq⟩ := formalTree_limit_approx B hB p hp b hk (by omega : k≤(j+1)+1) ha hcap' T
  let D := rawHat g p hp (j+1+h) (directedMatrix b (j+1+h) (patchTarget dup T))
  refine ⟨q,U,D,hU,?_,?_,hq⟩
  · rw [projectionCoords_spec 1 zero_lt_one p hp (j+1+h) x]
    change (s (j+1)).mu*ρ≤(φ (rawHat g p hp (j+1+h) _ (rawRealize g p (j+1+h) v))).re
    erw [rawHat_spec g p hp (j+1+h) _ 0 v,rawDual_pair 1 zero_lt_one p (j+1+h) φ]
    have hp_pair := (mul_le_mul_of_nonneg_left (hfrac h) (s (j+1)).mu_pos.le).trans hT
    cases b
    · exact hp_pair
    · simp only [directedMatrix,if_true]
      erw [rawAdjoint_reverse_re _ (cellWeight_pos g (j+1+h))]
      exact hp_pair
  · calc
      ‖D-U‖≤(s (j+1)).mu*(2*dyadic (j+1+4)) := he
      _ ≤ (s (j+1)).mu*(ρ/4) := mul_le_mul_of_nonneg_left hγ (s (j+1)).mu_pos.le
      _ = _ := by ring

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalTowerWindow.lean -/

/-! Reuse the geometric first-hit/dual mass argument with an arbitrary lower
stage cutoff. This cutoff is required because the normalized series enters
the expanding coefficient class only eventually. The argument is entirely
independent of which actual matrix sequence is chosen. Uncompiled source. -/
noncomputable section
open MeasureTheory Classical Filter Polynomial
open scoped BigOperators ENNReal Topology
namespace PositiveInvariantSubspace.LJW
local notation "g" => powerCellLayout 1 zero_lt_one

theorem formalFirstHit_forward_fraction (p : Exponent) (hp : p.val≠⊤) (k : ℕ) (hk : 0< k)
    (lowerStage : ℕ) (x : L p) (φ : L p→L[ℂ]ℂ) (hx : ‖x‖=1) (hφ : ‖φ‖=1) :
    ∃ (j : ℕ) (ρ : ℝ),lowerStage≤ j ∧ k≤ j+1 ∧ 0<ρ ∧
      2*dyadic (j+1+4)≤ρ/4 ∧ ∀ h,ρ≤ reachFraction 1 zero_lt_one k j h (projectionCoords 1 zero_lt_one p hp (j+1+h) x) (rawDualCoeffs 1 zero_lt_one p (j+1+h) φ) := by
  classical
  obtain ⟨C,α,hC,hα,hprobe⟩ := uniform_late_half_probe g p hp φ hφ true
  obtain ⟨M,hM,hcut⟩ := firstHit_dual_cutoff p hp α hα
  have hM0 : 0< M := by linarith
  let ρ : ℝ := α/(4*M)
  have hρ : 0<ρ := by unfold ρ; positivity
  let c := ‖intoOne p x‖
  have hc : 0< c := by
    apply norm_pos_iff.mpr
    intro hz
    have hzero : x=0 := intoOne_injective p (by rw [hz,map_zero])
    rw [hzero,norm_zero] at hx
    norm_num at hx
  have hc1 : c≤1 := (intoOneLinear_bound p x).trans hx.le
  let r := p.val.toReal
  have hr : 0< r := lt_of_lt_of_le zero_lt_one (finiteExponent_ge_one p hp)
  let ε : ℝ := min (c/4) ((c/8)*ρ^r⁻¹)
  have hε : 0<ε := lt_min (by linarith) (by positivity)
  have hproj : ∀ᶠ n in atTop, ‖x-rawProjection g p hp n x‖<ε := by
    have ht := ((tendsto_const_nhds (x:=x)).sub (rawProjection_tendsto g p hp x)).norm
    rw [sub_self,norm_zero] at ht
    exact ht.eventually (gt_mem_nhds hε)
  obtain ⟨n1,hn1⟩ := eventually_atTop.1 hproj
  have hdy : Tendsto (fun n:ℕ=>2*dyadic (n+1+4)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n:ℕ=> dyadic (n+1+4)) atTop (𝓝 0) := by
      unfold dyadic
      simpa [Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num)).comp (tendsto_add_atTop_nat 5)
    simpa only [mul_zero] using (tendsto_const_nhds (x:=(2:ℝ))).mul ht
  obtain ⟨n2,hn2⟩ := eventually_atTop.1 (hdy.eventually (gt_mem_nhds (by linarith : 0<ρ/4)))
  obtain ⟨n3,hn3⟩ := exists_nat_ge (max M (max (4/c) (4/α)))
  let n0 := max lowerStage (max k (max n1 (max n2 n3)))
  obtain ⟨j,hj,z,hz,hz0,hzval⟩ := hprobe n0
  have hlow : lowerStage≤ j := by unfold n0 at hj; omega
  have hj1 : n1≤ j := by unfold n0 at hj; omega
  have hj2 : n2≤ j := by unfold n0 at hj; omega
  have hj3 : n3≤ j := by unfold n0 at hj; omega
  have hkj : k≤ j+1 := by unfold n0 at hj; omega
  have hjr : (n3:ℝ)≤ j := by exact_mod_cast hj3
  have hMbound : M≤ nodeTestUpper j := by
    have h := (le_max_left M (max (4/c) (4/α))).trans (hn3.trans hjr)
    unfold nodeTestUpper
    linarith
  have hVbound : (2:ℝ)≤ nodeTestUpper j := by unfold nodeTestUpper; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hjpos : 0<(j:ℝ)+4 := by positivity
  have hclow : nodeTestLower j≤ c/4 := by
    have h := (le_max_left (4/c) (4/α)).trans ((le_max_right M _).trans (hn3.trans hjr))
    unfold nodeTestLower
    apply (div_le_iff₀ hjpos).mpr
    have hmul := (div_le_iff₀ hc).mp h
    nlinarith
  have halow : nodeTestLower j≤α/4 := by
    have h := (le_max_right (4/c) (4/α)).trans ((le_max_right M _).trans (hn3.trans hjr))
    unfold nodeTestLower
    apply (div_le_iff₀ hjpos).mpr
    have hmul := (div_le_iff₀ hα).mp h
    nlinarith
  let a := projectionCoords 1 zero_lt_one p hp j x
  have ha : rawRealize g p j a=rawProjection g p hp j x := (projectionCoords_spec 1 zero_lt_one p hp j x).symm
  have herr : ‖x-rawRealize g p j a‖≤ε := by rw [ha]; exact (hn1 j hj1).le
  have hanorm : ‖rawRealize g p j a‖≤1 := by
    rw [ha]
    exact ((rawProjection g p hp j).le_opNorm x).trans (by rw [hx,mul_one]; exact (rawProjection_spec g p hp j).2)
  have haU : rawL1 (cellWeight g j) a≤1+c/4 := by
    have h := (rawL1_le_realize_norm g p hp j a).trans hanorm
    linarith
  have hal1 : 3*c/4≤ rawL1 (cellWeight g j) a := by
    rw [rawL1_eq_oneNorm,←intoOne_realize g p j a]
    have h := norm_add_le (intoOne p x-intoOne p (rawRealize g p j a)) (intoOne p (rawRealize g p j a))
    rw [sub_add_cancel,←map_sub] at h
    have hb := intoOneLinear_bound p (x-rawRealize g p j a)
    have he := herr.trans (min_le_left _ _)
    change c≤_ at h
    change ‖intoOne p (x-rawRealize g p j a)‖ ≤ _ at hb
    linarith only [h, hb, he]
  have herrpow : ‖x-rawRealize g p j a‖^r≤(c/8)^r*ρ := by
    calc
      _ ≤ ((c/8)*ρ^r⁻¹)^r := Real.rpow_le_rpow (norm_nonneg _) (herr.trans (min_le_right _ _)) hr.le
      _ = _ := by rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ.le _),←Real.rpow_mul hρ.le,inv_mul_cancel₀ hr.ne',Real.rpow_one]
  refine ⟨j,ρ,hlow,hkj,hρ,(hn2 j hj2).le,?_⟩
  intro h
  apply reachFraction_of_early_witness 1 zero_lt_one p hp k j h hk hkj x φ hφ.le a z c C α M
    hc hc1 hC hα hM0 hal1 haU hz (by rw [←halfCells_copyMask 1 zero_lt_one j true]; exact hz0)
    (by simpa [mul_comm C α] using hzval) hcut herrpow hVbound hMbound hclow halow
  intro t
  refine ⟨0,?_,?_⟩ <;> intro i _ <;> simp [Nat.ModEq,Nat.mod_one]

theorem formalFirstHit_backward_fraction (p : Exponent) (hp : p.val≠⊤) (k : ℕ) (hk : 0< k)
    (lowerStage : ℕ) (x : L p) (φ : L p→L[ℂ]ℂ) (hx : ‖x‖=1) (hφ : ‖φ‖=1) :
    ∃ (j : ℕ) (ρ : ℝ),lowerStage≤ j ∧ k≤ j+1 ∧ 0<ρ ∧
      2*dyadic (j+1+4)≤ρ/4 ∧ ∀ h,ρ≤ reachFraction 1 zero_lt_one k j h (rawDualCoeffs 1 zero_lt_one p (j+1+h) φ) (projectionCoords 1 zero_lt_one p hp (j+1+h) x) := by
  classical
  obtain ⟨C,α,hC,hα,hprobe⟩ := uniform_late_half_probe g p hp φ hφ false
  obtain ⟨M,hM,hcut⟩ := firstHit_dual_cutoff p hp α hα
  have hM0 : 0< M := by linarith
  let ρ : ℝ := α/(4*M)
  have hρ : 0<ρ := by unfold ρ; positivity
  let c := ‖intoOne p x‖
  have hc : 0< c := by
    apply norm_pos_iff.mpr
    intro hz
    have hzero : x=0 := intoOne_injective p (by rw [hz,map_zero])
    rw [hzero,norm_zero] at hx
    norm_num at hx
  have hc1 : c≤1 := (intoOneLinear_bound p x).trans hx.le
  let r := p.val.toReal
  have hr : 0< r := lt_of_lt_of_le zero_lt_one (finiteExponent_ge_one p hp)
  let ε : ℝ := min (c/4) ((c/8)*ρ^r⁻¹)
  have hε : 0<ε := lt_min (by linarith) (by positivity)
  have hproj : ∀ᶠ n in atTop, ‖x-rawProjection g p hp n x‖<ε := by
    have ht := ((tendsto_const_nhds (x:=x)).sub (rawProjection_tendsto g p hp x)).norm
    rw [sub_self,norm_zero] at ht
    exact ht.eventually (gt_mem_nhds hε)
  obtain ⟨n1,hn1⟩ := eventually_atTop.1 hproj
  have hdy : Tendsto (fun n:ℕ=>2*dyadic (n+1+4)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n:ℕ=> dyadic (n+1+4)) atTop (𝓝 0) := by
      unfold dyadic
      simpa [Function.comp_def,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤2⁻¹) (by norm_num)).comp (tendsto_add_atTop_nat 5)
    simpa only [mul_zero] using (tendsto_const_nhds (x:=(2:ℝ))).mul ht
  obtain ⟨n2,hn2⟩ := eventually_atTop.1 (hdy.eventually (gt_mem_nhds (by linarith : 0<ρ/4)))
  obtain ⟨n3,hn3⟩ := exists_nat_ge (max M (max (4/c) (4/α)))
  let n0 := max lowerStage (max k (max n1 (max n2 n3)))
  obtain ⟨j,hj,z,hz,hz0,hzval⟩ := hprobe n0
  have hlow : lowerStage≤ j := by unfold n0 at hj; omega
  have hj1 : n1≤ j := by unfold n0 at hj; omega
  have hj2 : n2≤ j := by unfold n0 at hj; omega
  have hj3 : n3≤ j := by unfold n0 at hj; omega
  have hkj : k≤ j+1 := by unfold n0 at hj; omega
  have hjr : (n3:ℝ)≤ j := by exact_mod_cast hj3
  have hMbound : M≤ nodeTestUpper j := by
    have h := (le_max_left M (max (4/c) (4/α))).trans (hn3.trans hjr)
    unfold nodeTestUpper
    linarith
  have hVbound : (2:ℝ)≤ nodeTestUpper j := by unfold nodeTestUpper; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hjpos : 0<(j:ℝ)+4 := by positivity
  have hclow : nodeTestLower j≤ c/4 := by
    have h := (le_max_left (4/c) (4/α)).trans ((le_max_right M _).trans (hn3.trans hjr))
    unfold nodeTestLower
    apply (div_le_iff₀ hjpos).mpr
    have hmul := (div_le_iff₀ hc).mp h
    nlinarith
  have halow : nodeTestLower j≤α/4 := by
    have h := (le_max_right (4/c) (4/α)).trans ((le_max_right M _).trans (hn3.trans hjr))
    unfold nodeTestLower
    apply (div_le_iff₀ hjpos).mpr
    have hmul := (div_le_iff₀ hα).mp h
    nlinarith
  let a := projectionCoords 1 zero_lt_one p hp j x
  have ha : rawRealize g p j a=rawProjection g p hp j x := (projectionCoords_spec 1 zero_lt_one p hp j x).symm
  have herr : ‖x-rawRealize g p j a‖≤ε := by rw [ha]; exact (hn1 j hj1).le
  have hanorm : ‖rawRealize g p j a‖≤1 := by
    rw [ha]
    exact ((rawProjection g p hp j).le_opNorm x).trans (by rw [hx,mul_one]; exact (rawProjection_spec g p hp j).2)
  have haU : rawL1 (cellWeight g j) a≤1+c/4 := by
    have h := (rawL1_le_realize_norm g p hp j a).trans hanorm
    linarith
  have hal1 : 3*c/4≤ rawL1 (cellWeight g j) a := by
    rw [rawL1_eq_oneNorm,←intoOne_realize g p j a]
    have h := norm_add_le (intoOne p x-intoOne p (rawRealize g p j a)) (intoOne p (rawRealize g p j a))
    rw [sub_add_cancel,←map_sub] at h
    have hb := intoOneLinear_bound p (x-rawRealize g p j a)
    have he := herr.trans (min_le_left _ _)
    change c≤_ at h
    change ‖intoOne p (x-rawRealize g p j a)‖ ≤ _ at hb
    linarith only [h, hb, he]
  have herrpow : ‖x-rawRealize g p j a‖^r≤(c/8)^r*ρ := by
    calc
      _ ≤ ((c/8)*ρ^r⁻¹)^r := Real.rpow_le_rpow (norm_nonneg _) (herr.trans (min_le_right _ _)) hr.le
      _ = _ := by rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ.le _),←Real.rpow_mul hρ.le,inv_mul_cancel₀ hr.ne',Real.rpow_one]
  refine ⟨j,ρ,hlow,hkj,hρ,(hn2 j hj2).le,?_⟩
  intro h
  apply backwardFraction_of_early_witness 1 zero_lt_one p hp k j h hk hkj x φ hφ.le a z c C α M
    hc hc1 hC hα hM0 hal1 haU hz (by rw [←halfCells_copyMask 1 zero_lt_one j false]; exact hz0)
    (by simpa [mul_comm C α] using hzval) hcut herrpow hVbound hMbound hclow halow
  intro t
  refine ⟨0,?_,?_⟩ <;> intro i _ <;> simp [Nat.ModEq,Nat.mod_one]

theorem formalFirstHit_fraction (p : Exponent) (hp : p.val≠⊤) (b : Bool) (k : ℕ) (hk : 0< k)
    (lowerStage : ℕ) (x : L p) (φ : L p→L[ℂ]ℂ) (hx : ‖x‖=1) (hφ : ‖φ‖=1) :
    ∃ (j : ℕ) (ρ : ℝ),lowerStage≤ j ∧ k≤ j+1 ∧ 0<ρ ∧
      2*dyadic (j+1+4)≤ρ/4 ∧ ∀ h,ρ≤ reachFraction 1 zero_lt_one k j h
      (if b then rawDualCoeffs 1 zero_lt_one p (j+1+h) φ else projectionCoords 1 zero_lt_one p hp (j+1+h) x)
      (if b then projectionCoords 1 zero_lt_one p hp (j+1+h) x else rawDualCoeffs 1 zero_lt_one p (j+1+h) φ) := by
  cases b
  · simpa using formalFirstHit_forward_fraction p hp k hk lowerStage x φ hx hφ
  · simpa using formalFirstHit_backward_fraction p hp k hk lowerStage x φ hx hφ

variable (B : ℕ→ℝ) (hB : ∀ j,1≤ B j)
local notation "s" => formalNodes B hB

/-- Ordinary norm-cyclicity for every normalized, dominated formal sequence
and both directions, in the true Lebesgue Lp at every finite p. -/
theorem formalLimit_normalized_transitive (p : Exponent) (hp : p.val≠⊤) (b : Bool)
    (a : ℕ→ℂ) (k : ℕ) (ha : NormalizedSeries a k) (hdom : Dominated B a) :
    TransitiveAt p (EvalSeries p (formalLimit B hB p hp b) (directedSeries b a)) := by
  obtain ⟨C,hC,hcoeff⟩ := hdom
  obtain ⟨lowerStage,hlower⟩ := exists_nat_ge C
  apply transitiveAt_of_fixed_reach_windows p _ (rawProjection g p hp) (fun n=> formalGamma B (s n))
  · intro n; exact (rawProjection_spec g p hp n).2
  · intro x
    simpa only [sub_self,norm_zero] using ((tendsto_const_nhds (x:=x)).sub (rawProjection_tendsto g p hp x)).norm
  · exact formalGamma_tendsto B hB
  · intro x φ hx hφ
    obtain ⟨j,ρ,hj,hkj,hρ,hγ,hfrac⟩ := formalFirstHit_fraction p hp b k ha.1 lowerStage x φ hx hφ
    have hCj : C≤ formalCoeffCap j := by
      unfold formalCoeffCap
      have hj' : (lowerStage:ℝ)≤ j := by exact_mod_cast hj
      linarith
    have hcap (i : ℕ) : ‖a i‖≤ formalCoeffCap j*B i :=
      (hcoeff i).trans (mul_le_mul_of_nonneg_right hCj (zero_le_one.trans (hB i)))
    exact formalWindow_of_fraction B hB p hp b a k j ha.1 hkj ha hcap x φ ρ hρ hγ hfrac

end PositiveInvariantSubspace.LJW

end

/- Work25 source file: FormalClosure.lean -/

/-! Assemble the unchanged complex-Lp formal-series target. Every nonzero
coefficient sequence is normalized by its first nonzero coefficient, after
the common positive pair has been chosen. Transfer evaluation to the actual
infinite operator, including compatibility and the weak-star endpoint.
This is written source, not a claim of compilation or kernel verification. -/
noncomputable section
open MeasureTheory Polynomial Filter Classical
open scoped Matrix BigOperators Topology ENNReal
namespace PositiveInvariantSubspace.LJW

/-- Normalize an arbitrary nonzero dominated sequence by its first nonzero
coefficient. The coefficient envelope is NOT chosen after the sequence. -/
theorem normalize_dominated_series (B : ℕ→ℝ) (a : ℕ→ℂ) (ha : a≠0) (hd : Dominated B a) :
    ∃ (z : ℂ) (k : ℕ) (f : ℕ→ℂ),z≠0 ∧ NormalizedSeries f k ∧ Dominated B f ∧
      ∀ j,a j=z*f j := by
  have hne : ∃ j,a j≠0 := by
    by_contra h
    push_neg at h
    exact ha (funext h)
  let i := Nat.find hne
  let z := a i
  have hz : z≠0 := Nat.find_spec hne
  let f := fun j=>z⁻¹*a j
  refine ⟨z,i+1,f,hz,?_,?_,?_⟩
  · refine ⟨by omega,?_,?_⟩
    · simp [f,z,hz]
    · intro j hj
      have hj' : a j=0 := by
        by_contra h
        have hle : i≤j := Nat.find_min' hne h
        omega
      simp [f,hj']
  · obtain ⟨C,hC,hb⟩ := hd
    refine ⟨‖z‖⁻¹*C,mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) hC,?_⟩
    intro j
    change ‖z⁻¹*a j‖≤_
    rw [norm_mul,norm_inv,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb j) (inv_nonneg.mpr (norm_nonneg _))
  · intro j
    simp only [f,←mul_assoc,mul_inv_cancel₀ hz,one_mul]

theorem conjugateSeries_dominated (B : ℕ→ℝ) (a : ℕ→ℂ) (ha : Dominated B a) :
    Dominated B (conjugateSeries a) := by
  obtain ⟨C,hC,h⟩ := ha
  exact ⟨C,hC,conjugateSeries_bound a B C h⟩

theorem conjugateSeries_ne_zero (a : ℕ→ℂ) (ha : a≠0) : conjugateSeries a≠0 := by
  intro h
  apply ha
  calc
    a=conjugateSeries (conjugateSeries a) := (conjugateSeries_twice a).symm
    _=0 := by rw [h]; funext j; simp [conjugateSeries]

/-- Multiplying the generator by a nonzero scalar does not change its
polynomial orbit. This does not use transitivity of a different operator. -/
theorem transitiveAt_smul (p : Exponent) (A : Op ℂ (L p)) (hA : TransitiveAt p A)
    (z : ℂ) (hz : z≠0) : TransitiveAt p (z • A) := by
  intro x hx
  have hsub : orbit A x ⊆ orbit (z • A) x := by
    rintro y ⟨q,rfl⟩
    refine ⟨q.comp (C z⁻¹*X),?_⟩
    have he : aeval (z • A) (C z⁻¹*X)=A := by
      rw [map_mul,aeval_C,aeval_X,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,smul_smul]
      simp [hz]
    dsimp only
    rw [aeval_comp,he]
  exact (hA x hx).mono hsub

variable (B : ℕ→ℝ) (hB : ∀ j,1≤B j)

local notation "h1" => oneExp_finite

theorem formalEval_normalized_transitive (p : Exponent) (hp : p.val≠⊤) (b : Bool)
    (a : ℕ→ℂ) (k : ℕ) (ha : NormalizedSeries a k) (hd : Dominated B a) :
    TransitiveAt p (EvalSeries p (formalFamily B hB b p) a) := by
  rw [formalFamily_finite B hB b p hp]
  cases b
  · exact formalLimit_normalized_transitive B hB p hp false a k ha hd
  · have h := formalLimit_normalized_transitive B hB p hp true (conjugateSeries a) k
      (conjugateSeries_normalized a k ha) (conjugateSeries_dominated B a hd)
    simpa only [directedSeries,if_true,conjugateSeries_twice] using h

/-- Partial sums of the actual operator-norm-convergent series. -/
theorem formalEval_partial_tendsto (b : Bool) (p : Exponent) (a : ℕ→ℂ) (ha : Dominated B a) :
    Tendsto (fun n : ℕ=>∑ j∈Finset.range n,a j • (formalFamily B hB b p)^(j+1)) atTop
      (𝓝 (EvalSeries p (formalFamily B hB b p) a)) :=
  (formalEval_summable B hB b p a ha).hasSum.tendsto_sum_nat

/-- Absolute convergence allows extraction of the nonzero leading scalar. -/
theorem formalEval_scale (b : Bool) (p : Exponent) (a f : ℕ→ℂ) (z : ℂ)
    (ha : Dominated B a) (hf : Dominated B f) (he : ∀ j,a j=z*f j) :
    EvalSeries p (formalFamily B hB b p) a=z • EvalSeries p (formalFamily B hB b p) f := by
  have hA := formalEval_partial_tendsto B hB b p a ha
  have hF := (tendsto_const_nhds (x := z)).smul (formalEval_partial_tendsto B hB b p f hf)
  apply tendsto_nhds_unique hA
  apply hF.congr
  intro n
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [he j,mul_smul]

/-- All nonzero dominated formal series, without normalized-leading-term
restrictions. The operator family is the already chosen one. -/
theorem formalEval_transitive (p : Exponent) (hp : p.val≠⊤) (b : Bool)
    (a : ℕ→ℂ) (ha : a≠0) (hd : Dominated B a) :
    TransitiveAt p (EvalSeries p (formalFamily B hB b p) a) := by
  obtain ⟨z,k,f,hz,hn,hf,he⟩ := normalize_dominated_series B a ha hd
  rw [formalEval_scale B hB b p a f z hd hf he]
  exact transitiveAt_smul p _ (formalEval_normalized_transitive B hB p hp b f k hn hf) z hz

/-- The common injection into L¹ intertwines every finite power of the
single family, not just the original generator. -/
theorem intoOne_formalFamily_pow (b : Bool) (p : Exponent) (k : ℕ) (x : L p) :
    intoOne p (((formalFamily B hB b p)^k) x)=((formalFamily B hB b oneExp)^k) (intoOne p x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ',ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      intoOne_formalFamily B hB b p,←formalFamily_finite B hB b oneExp h1,ih]

/-- Pass finite sums through the continuous L¹ inclusion and take the
actual absolute operator-norm limit. -/
theorem intoOne_formalEval (b : Bool) (p : Exponent) (a : ℕ→ℂ) (ha : Dominated B a) (x : L p) :
    intoOne p ((EvalSeries p (formalFamily B hB b p) a) x)=
      (EvalSeries oneExp (formalFamily B hB b oneExp) a) (intoOne p x) := by
  let A := fun n : ℕ=>∑ j∈Finset.range n,a j • (formalFamily B hB b p)^(j+1)
  let U := fun n : ℕ=>∑ j∈Finset.range n,a j • (formalFamily B hB b oneExp)^(j+1)
  have hA := formalEval_partial_tendsto B hB b p a ha
  have hU := formalEval_partial_tendsto B hB b oneExp a ha
  have hl := (intoOne p).continuous.continuousAt.tendsto.comp
    ((ContinuousLinearMap.apply ℂ (L p) x).continuous.continuousAt.tendsto.comp hA)
  have hr := (ContinuousLinearMap.apply ℂ (L oneExp) (intoOne p x)).continuous.continuousAt.tendsto.comp hU
  apply tendsto_nhds_unique hl
  apply hr.congr
  intro n
  change U n (intoOne p x)=intoOne p (A n x)
  simp only [U,A,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [intoOne_formalFamily_pow B hB b p]

theorem formalEval_compatible (b : Bool) (a : ℕ→ℂ) (ha : Dominated B a) :
    Compatible (fun p=>EvalSeries p (formalFamily B hB b p) a) := by
  intro p q x y hxy
  have h : intoOne p x=intoOne q y :=
    Lp.ext ((intoOne_ae p x).trans (hxy.trans (intoOne_ae q y).symm))
  have he : intoOne p ((EvalSeries p (formalFamily B hB b p) a) x)=
      intoOne q ((EvalSeries q (formalFamily B hB b q) a) y) := by
    rw [intoOne_formalEval B hB b p a ha,intoOne_formalEval B hB b q a ha,h]
  exact (intoOne_ae p _).symm.trans
    ((show ⇑(intoOne p ((EvalSeries p (formalFamily B hB b p) a) x))=ᵐ[lebesgue]
        ⇑(intoOne q ((EvalSeries q (formalFamily B hB b q) a) y)) by rw [he]).trans (intoOne_ae q _))

/-- Conjugate the coefficients when exchanging the actual Lp integral
pairing. The convergence proof is valid at the 1/infinity endpoints. -/
theorem formalEval_pair (b : Bool) (p q : Exponent) (hc : p.val⁻¹+q.val⁻¹=1)
    (a : ℕ→ℂ) (ha : Dominated B a) (x : L p) (y : L q) :
    pairing p q ((EvalSeries p (formalFamily B hB b p) a) x) y=
      pairing p q x ((EvalSeries q (formalFamily B hB (!b) q) (conjugateSeries a)) y) := by
  let A := fun n : ℕ=>∑ j∈Finset.range n,a j • (formalFamily B hB b p)^(j+1)
  let U := fun n : ℕ=>∑ j∈Finset.range n,conjugateSeries a j • (formalFamily B hB (!b) q)^(j+1)
  have hA := formalEval_partial_tendsto B hB b p a ha
  have hU := formalEval_partial_tendsto B hB (!b) q (conjugateSeries a) (conjugateSeries_dominated B a ha)
  have hl := (pairing_continuous p q hc).continuousAt.tendsto.comp
    (((ContinuousLinearMap.apply ℂ (L p) x).continuous.continuousAt.tendsto.comp hA).prodMk_nhds (tendsto_const_nhds (x := y)))
  have hr := (pairing_continuous p q hc).continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := x)).prodMk_nhds ((ContinuousLinearMap.apply ℂ (L q) y).continuous.continuousAt.tendsto.comp hU))
  apply tendsto_nhds_unique hl
  apply hr.congr
  intro n
  change pairing p q x (U n y)=pairing p q (A n x) y
  simp only [A,U,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply]
  rw [pairing_sum_right p q hc,pairing_sum_left p q hc]
  apply Finset.sum_congr rfl
  intro j _
  rw [pairing_smul_right p q,pairing_smul_left p q,conjugateSeries,star_star,
    pairing_pow p q _ _ (formalFamily_pair B hB b p q hc) (j+1)]

/-- Weak-star transitivity follows from ordinary transitivity of the opposite
L¹ series operator, using the nondegenerate actual integral pairing. -/
theorem formalEval_weakStar (b : Bool) (a : ℕ→ℂ) (ha : a≠0) (hd : Dominated B a) :
    WeakStarTransitive (EvalSeries infExp (formalFamily B hB b infExp) a) := by
  intro x y hx hy
  let A := EvalSeries infExp (formalFamily B hB b infExp) a
  let U := EvalSeries oneExp (formalFamily B hB (!b) oneExp) (conjugateSeries a)
  have hc : infExp.val⁻¹+oneExp.val⁻¹=1 := by norm_num [infExp,oneExp]
  have hAU (f : L infExp) (g : L oneExp) : pairing infExp oneExp (A f) g=pairing infExp oneExp f (U g) :=
    formalEval_pair B hB b infExp oneExp hc a hd f g
  by_contra hnone
  push_neg at hnone
  have hz (q : ℂ[X]) : pairing infExp oneExp x ((aeval U q) y)=0 := by
    rw [←pairing_conjugate_eval infExp oneExp hc A U hAU q x y]
    exact hnone (conjugatePoly q)
  have hclosed : IsClosed {z : L oneExp | pairing infExp oneExp x z=0} :=
    isClosed_eq ((pairing_continuous infExp oneExp hc).comp (continuous_const.prodMk continuous_id)) continuous_const
  have hcyc : Cyclic U y := formalEval_transitive B hB oneExp h1 (!b) (conjugateSeries a)
    (conjugateSeries_ne_zero a ha) (conjugateSeries_dominated B a hd) y hy
  have hsub : orbit U y⊆{z : L oneExp | pairing infExp oneExp x z=0} := by
    rintro z ⟨q,rfl⟩
    exact hz q
  have hm : intoOne infExp x ∈ closure (orbit U y) := by
    rw [dense_iff_closure_eq.mp hcyc]; trivial
  exact infinity_self_pair_nonzero x hx (closure_minimal hsub hclosed hm)

/-- Second final existence theorem. The target in Targets.lean is unchanged.
The entire proof depends on the concrete envelope-dependent recursive
construction, not on an extra hypothesis of Split, Reach or transitivity. -/
theorem common_formal_series : CommonFormalSeriesTarget := by
  intro B hB
  let F := formalCommonPair B hB
  have hT := formalFamily_envelope_sum B hB false
  have hS := formalFamily_envelope_sum B hB true
  refine ⟨F,hT.1,hS.1,hT.2,hS.2,?_⟩
  intro a ha hd
  obtain ⟨C,hC,hcap⟩ := hd
  have hdom : Dominated B a := ⟨C,hC,hcap⟩
  refine ⟨?_,formalEval_compatible B hB false a hdom,formalEval_compatible B hB true a hdom,?_,
    formalEval_weakStar B hB false a ha hdom,formalEval_weakStar B hB true a ha hdom⟩
  · intro p
    exact ⟨(formalEval_abs_bound B hB false p a C hC hcap).1,
      (formalEval_abs_bound B hB true p a C hC hcap).1⟩
  · intro p hp
    exact ⟨formalEval_transitive B hB p hp false a ha hdom,
      formalEval_transitive B hB p hp true a ha hdom⟩

end PositiveInvariantSubspace.LJW

end
