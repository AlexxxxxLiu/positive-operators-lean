import PositiveInvariantSubspace.LJW.SeriesBounds

/-! Exact targets for the two written candidate results, not existence theorems.

* All spaces use the actual nonatomic unit-interval Lebesgue measure.
* `Compatible` says that the operators agree a.e. on intersections, so an
  unrelated existential operator for each p cannot establish the targets.
* `Cyclic` is the norm-dense polynomial orbit definition in the upstream Basic.
* The endpoint p = ∞ is separated only by the L¹ pairing.
* A positive series is not assumed; complex coefficients may have any sign.
  The envelope is chosen before the family, and the coefficients afterward.
-/
noncomputable section
open MeasureTheory Polynomial
open scoped ComplexOrder ENNReal Topology

namespace PositiveInvariantSubspace.LJW

abbrev Exponent := {p : ℝ≥0∞ // 1 ≤ p}
instance exponentFact (p : Exponent) : Fact (1 ≤ p.val) := ⟨p.property⟩

abbrev L (p : Exponent) := Lp ℂ p.val lebesgue
abbrev Family := (p : Exponent) → Op ℂ (L p)

def oneExp : Exponent := ⟨1, le_rfl⟩
def infExp : Exponent := ⟨⊤, le_top⟩

/-- Equality a.e. on every intersection of two actual Lebesgue Lp spaces. -/
def Compatible (F : Family) : Prop :=
  ∀ (p q : Exponent) (f : L p) (g : L q),
    (fun x => f x) =ᵐ[lebesgue] (fun x => g x) →
    (fun x => F p f x) =ᵐ[lebesgue] (fun x => F q g x)

def LatticePositiveAt (p : Exponent) (T : Op ℂ (L p)) : Prop :=
  ∀ f : L p, (∀ᵐ x ∂lebesgue, 0 ≤ f x) →
    ∀ᵐ x ∂lebesgue, 0 ≤ T f x

def TransitiveAt (p : Exponent) (T : Op ℂ (L p)) : Prop :=
  ∀ f : L p, f ≠ 0 → Cyclic T f

/-- Pairings are used for conjugate exponents; `star` is complex conjugation. -/
def pairing (p q : Exponent) (f : L p) (g : L q) : ℂ :=
  ∫ x, f x * star (g x) ∂lebesgue

def WeakStarTransitive (T : Op ℂ (L infExp)) : Prop :=
  ∀ (f : L infExp) (w : L oneExp), f ≠ 0 → w ≠ 0 →
    ∃ q : ℂ[X], pairing infExp oneExp ((aeval T q) f) w ≠ 0

/-- A common pair of contraction families, consistent on intersections.
The two families must be adjoint for the actual integral duality. -/
structure CommonPositivePair where
  T : Family
  S : Family
  compatibleT : Compatible T
  compatibleS : Compatible S
  positiveT : ∀ p, LatticePositiveAt p (T p)
  positiveS : ∀ p, LatticePositiveAt p (S p)
  contractionT : ∀ p, ‖T p‖ ≤ 1
  contractionS : ∀ p, ‖S p‖ ≤ 1
  quasiNilT : ∀ p, spectralRadius ℂ (T p) = 0
  quasiNilS : ∀ p, spectralRadius ℂ (S p) = 0
  paired : ∀ (p q : Exponent), p.val⁻¹ + q.val⁻¹ = 1 →
    ∀ (f : L p) (g : L q), pairing p q (T p f) g = pairing p q f (S q g)

/-- Core of run06, with period N = 1. Ordinary transitivity at every finite p;
weak-star transitivity, not norm transitivity, at p = ∞. -/
def AllPowers (F : CommonPositivePair) : Prop :=
  (∀ (p : Exponent), p.val ≠ ⊤ → ∀ k : ℕ, 0 < k →
    TransitiveAt p (F.T p ^ k) ∧ TransitiveAt p (F.S p ^ k)) ∧
  (∀ k : ℕ, 0 < k → WeakStarTransitive (F.T infExp ^ k) ∧
    WeakStarTransitive (F.S infExp ^ k))

def CommonAllPowersTarget : Prop := ∃ F : CommonPositivePair, AllPowers F

/-- Grade sectors are measurable subsets of the unit interval, not ℓp coordinates. -/
def SupportedOn (p : Exponent) (A : Set unitInterval) (f : L p) : Prop :=
  ∀ᵐ x ∂lebesgue, x ∉ A → f x = 0

def sector (label : unitInterval → ℕ) (g r : ℕ) : Set unitInterval :=
  {x | label x % g = r}

def SectorCyclic (p : Exponent) (A : Set unitInterval) (T : Op ℂ (L p)) : Prop :=
  (∀ f, SupportedOn p A f → SupportedOn p A (T f)) ∧
  ∀ (f y : L p), f ≠ 0 → SupportedOn p A f → SupportedOn p A y →
    y ∈ closure (orbit T f)

def SectorWeakStar (A : Set unitInterval) (T : Op ℂ (L infExp)) : Prop :=
  (∀ f, SupportedOn infExp A f → SupportedOn infExp A (T f)) ∧
  ∀ (f : L infExp) (w : L oneExp), f ≠ 0 → w ≠ 0 →
    SupportedOn infExp A f → SupportedOn oneExp A w →
    ∃ q : ℂ[X], pairing infExp oneExp ((aeval T q) f) w ≠ 0

/-- Run06 general period target. The label has N positive-measure values;
the action shifts it by one. The conclusion quantifies all sectors, all powers
and all finite p. It is NOT a classification of every mixed linear subspace. -/
def CommonGradedPowersTarget : Prop :=
  ∀ N : ℕ, 0 < N → ∃ (F : CommonPositivePair) (label : unitInterval → ℕ),
    (∀ᵐ x ∂lebesgue, label x < N) ∧
    (∀ i : ℕ, MeasurableSet {x | label x = i}) ∧
    (∀ i : ℕ, i < N → 0 < lebesgue {x | label x = i}) ∧
    (∀ (p : Exponent) (i : ℕ) (f : L p), i < N →
      SupportedOn p {x | label x = i} f →
      SupportedOn p {x | label x = (i + 1) % N} (F.T p f) ∧
      SupportedOn p {x | label x = (i + N - 1) % N} (F.S p f)) ∧
    (∀ (p : Exponent), p.val ≠ ⊤ → ∀ k : ℕ, 0 < k →
      (TransitiveAt p (F.T p ^ k) ↔ Nat.Coprime k N) ∧
      (TransitiveAt p (F.S p ^ k) ↔ Nat.Coprime k N) ∧
      ∀ r : ℕ, r < Nat.gcd k N →
        SectorCyclic p (sector label (Nat.gcd k N) r) (F.T p ^ k) ∧
        SectorCyclic p (sector label (Nat.gcd k N) r) (F.S p ^ k)) ∧
    (∀ k : ℕ, 0 < k → ∀ r : ℕ, r < Nat.gcd k N →
      SectorWeakStar (sector label (Nat.gcd k N) r) (F.T infExp ^ k) ∧
      SectorWeakStar (sector label (Nat.gcd k N) r) (F.S infExp ^ k))

/-- Index n = degree n+1. Thus `a ≠ 0` excludes exactly the zero series with
zero constant term, and scalar shifts by an identity are not needed here. -/
def EvalSeries (p : Exponent) (T : Op ℂ (L p)) (a : ℕ → ℂ) : Op ℂ (L p) :=
  ∑' n, a n • T ^ (n + 1)

def EnvelopeNorm (F : Family) (B : ℕ → ℝ) (n : ℕ) : ℝ :=
  B n * max ‖F oneExp ^ (n + 1)‖ ‖F infExp ^ (n + 1)‖

def Dominated (B : ℕ → ℝ) (a : ℕ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖a n‖ ≤ C * B n

/-- The common-family assertion for run09 on Lebesgue Lp.
Explicit absolute summability prevents `tsum`'s default value on a divergent
series from weakening the goal. The fully symmetric-space extension is a
separate future module, not asserted by this Lp target. -/
def CommonFormalSeriesTarget : Prop :=
  ∀ B : ℕ → ℝ, (∀ n, 1 ≤ B n) → ∃ F : CommonPositivePair,
    Summable (EnvelopeNorm F.T B) ∧ Summable (EnvelopeNorm F.S B) ∧
    (∑' n, EnvelopeNorm F.T B n) ≤ 1 / 4 ∧
    (∑' n, EnvelopeNorm F.S B n) ≤ 1 / 4 ∧
    ∀ a : ℕ → ℂ, a ≠ 0 → Dominated B a →
      (∀ p : Exponent,
        Summable (fun n => ‖a n • F.T p ^ (n + 1)‖) ∧
        Summable (fun n => ‖a n • F.S p ^ (n + 1)‖)) ∧
      Compatible (fun p => EvalSeries p (F.T p) a) ∧
      Compatible (fun p => EvalSeries p (F.S p) a) ∧
      (∀ p : Exponent, p.val ≠ ⊤ →
        TransitiveAt p (EvalSeries p (F.T p) a) ∧
        TransitiveAt p (EvalSeries p (F.S p) a)) ∧
      WeakStarTransitive (EvalSeries infExp (F.T infExp) a) ∧
      WeakStarTransitive (EvalSeries infExp (F.S infExp) a)

end PositiveInvariantSubspace.LJW
