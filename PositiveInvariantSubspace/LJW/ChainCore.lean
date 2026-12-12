import PositiveInvariantSubspace.LJW.FiniteTransfer

/-! Explicit chain algebra. The initial input travels through every edge; the
inhomogeneous solution contains exactly the contributions of internal inputs.
All the identities here hold over the polynomial ring, not just at z=1. -/
noncomputable section
open Polynomial
open scoped BigOperators
namespace PositiveInvariantSubspace.LJW

section Chain
variable {R : Type*} [CommRing R]

def chainState (input weight : ℕ → R) (a : R) : ℕ → R
  | 0 => a
  | n+1 => input n + weight n * chainState input weight a n

theorem chainState_split (input weight : ℕ → R) (a : R) (n : ℕ) :
    chainState input weight a n = chainState input weight 0 n +
      (∏ i ∈ Finset.range n, weight i) * a := by
  induction n with
  | zero => simp [chainState]
  | succ n ih =>
    simp only [chainState,ih,Finset.prod_range_succ]
    ring

theorem chainState_zero (weight : ℕ → R) (n : ℕ) : chainState (fun _ => 0) weight 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [chainState,ih]

theorem chainState_homogeneous (weight : ℕ → R) (a : R) (n : ℕ) :
    chainState (fun _ => 0) weight a n = (∏ i ∈ Finset.range n, weight i) * a := by
  rw [chainState_split,chainState_zero,zero_add]

/-- A chain of length L has leading exponent H-L+1 and subsequent exponent 1.
The total exponent is H, independent of the chain length. -/
def chainExponent (H L j : ℕ) : ℕ := if j = 0 then H-L+1 else 1

theorem chain_prefix_exponent (H L n : ℕ) (hn : 0<n) :
    (∑ i ∈ Finset.range n, chainExponent H L i) = H-L+n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [chainExponent]
    | succ n =>
      rw [Finset.sum_range_succ,ih (by omega),chainExponent]
      simp
      <;> omega

theorem chain_total_exponent (H L : ℕ) (hL : 0<L) (hH : L≤H) :
    (∑ i ∈ Finset.range L, chainExponent H L i) = H := by
  rw [chain_prefix_exponent H L L hL]
  omega

/-- Actual polynomial transfer through the entire chain; the edge weights are
Q^exponent * z. This is a monomial with the same coefficient Q^H for every L. -/
theorem full_chain_monomial (Q : R) (H L : ℕ) (hL : 0<L) (hH : L≤H) :
    (∏ i ∈ Finset.range L, (C (Q ^ chainExponent H L i) * X : R[X])) = C (Q^H) * X^L := by
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]
  have hp (n : ℕ) :
      (∏ i ∈ Finset.range n, Q ^ chainExponent H L i) =
        Q ^ (∑ i ∈ Finset.range n, chainExponent H L i) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ,Finset.sum_range_succ,ih,pow_add]
  rw [← map_prod,hp,chain_total_exponent H L hL hH]

theorem full_chain_response (Q : R) (H L : ℕ) (hL : 0<L) (hH : L≤H) (a : R[X]) :
    chainState (fun _ => 0) (fun i => C (Q ^ chainExponent H L i)*X) a L =
      (C (Q^H)*X^L)*a := by
  rw [chainState_homogeneous,full_chain_monomial Q H L hL hH]

end Chain

/-- Every proper contiguous subpath has strictly smaller total exponent.
Prove with actual interval sums, including empty subpaths. -/
theorem proper_chain_exponent (H L s t : ℕ) (hL : 0<L) (hH : L≤H)
    (hst : s≤t) (ht : t≤L) (hproper : s ≠ 0 ∨ t ≠ L) :
    (∑ i ∈ Finset.Ico s t, chainExponent H L i) < H := by
  by_cases hs : s = 0
  · subst s
    have hne : t ≠ L := hproper.resolve_left (fun h => h rfl)
    have hI : Finset.Ico 0 t = Finset.range t := by ext i; simp
    rw [hI]
    by_cases ht0 : t = 0
    · simp [ht0]; omega
    · rw [chain_prefix_exponent H L t (by omega)]
      omega
  · have he : ∀ i ∈ Finset.Ico s t, chainExponent H L i = 1 := by
      intro i hi
      have hi' := (Finset.mem_Ico.mp hi).1
      have hin : i ≠ 0 := by omega
      simp [chainExponent,hin]
    rw [Finset.sum_congr rfl he,Finset.sum_const, Nat.nsmul_eq_mul,Nat.card_Ico,mul_one]
    omega

/-- Period-one residue schedule with separated windows, chosen BEFORE any
coupling tolerance. For general N use the gcd-compatible image of N modulo K. -/
def separatedLength (K C i : ℕ) : ℕ := K * C * (i+1) + i

theorem separatedLength_mod (K C i k : ℕ) (hk : k ∣ K) :
    (separatedLength K C i) % k = i % k := by
  have hd : k ∣ K*C*(i+1) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hk _) _
  simp [separatedLength,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd]

theorem separatedLength_gap (K C i j D : ℕ) (h : D ≤ K*C) (hij : i<j) :
    separatedLength K C i + D < separatedLength K C j := by
  have hp : K*C*(i+1) + K*C ≤ K*C*(j+1) := by
    have hh := Nat.mul_le_mul_left (K*C) (show i+2≤j+1 by omega)
    simpa only [Nat.mul_add,Nat.mul_one,show i+2=i+1+1 by omega] using hh
  unfold separatedLength
  omega

/-- For period one, this is the explicit residue choice for every coefficient. -/
def residueChoice (k j : ℕ) : ℕ := (k - j % k) % k

theorem residueChoice_add_mod (k j : ℕ) (hk : 0 < k) :
    (residueChoice k j + j) % k = 0 := by
  have hr := Nat.mod_lt j hk
  unfold residueChoice
  rw [Nat.add_mod, Nat.mod_mod]
  by_cases hz : j % k = 0
  · simp [hz]
  · have hlt : k - j % k < k := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsum : k - j % k + j % k = k := by omega
    rw [hsum, Nat.mod_self]

def selectedLength (K C k j : ℕ) : ℕ := separatedLength K C (residueChoice k j) + j

theorem selectedLength_mod (K C k j : ℕ) (hk : 0<k) (hdiv : k∣K) :
    selectedLength K C k j % k = 0 := by
  rw [selectedLength,Nat.add_mod,separatedLength_mod K C _ k hdiv]
  simpa only [← Nat.add_mod] using residueChoice_add_mod k j hk

theorem selectedLength_inj (K C k D : ℕ) (hD : D≤K*C) {i j : ℕ}
    (hi : i≤D) (hj : j≤D) (he : selectedLength K C k i = selectedLength K C k j) : i=j := by
  unfold selectedLength at he
  rcases lt_trichotomy (residueChoice k i) (residueChoice k j) with hlt|heq|hgt
  · have hgap := separatedLength_gap K C _ _ D hD hlt
    omega
  · rw [heq] at he; omega
  · have hgap := separatedLength_gap K C _ _ D hD hgt
    omega

end PositiveInvariantSubspace.LJW
