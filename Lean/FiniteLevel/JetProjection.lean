import JetOddError
/-!
# Resolving the low vertices into a leading and a small part

An auxiliary alphabet permits tagging real and imaginary pieces of one
Taylor coefficient separately, even if its real part vanishes. Only
five *input* functions have to agree. The error conclusion contains
no discrepancy in a connected expectation as a hypothesis.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet
open Vertices CountableRows Marked.Rows TagMoment Torus Torus.Vacuum Response
variable {ι α : Type} [Fintype ι] {n : ℕ} {P : Parameters}
    (V : Input ι α Colour.Triple ℂ) (tag : α → Option (Fin n)) (v : α → ℂ)
    (s : Spare P)


structure Leading (ι : Type) (n : ℕ) {P : Parameters} (s : Spare P) where
  Index : Type
  count : Countable Index
  W : Input ι Index Colour.Triple ℂ
  j : Fin n ↪ ι
  t : Index → Option (Fin n)
  u : Index → ℂ
  w : Index → ℂ
  order : LinearOrder ι
  row : letI := order; Row W (twice P s)
  hit : Support W j t
  quiet : Quiet W t u
  real : RealPart W P t w s

structure SameJets (b : Leading ι n s) : Prop where
  u₁ : U V P tag v s 1 = U b.W P b.t b.u s 1
  u₂ : U V P tag v s 2 = U b.W P b.t b.u s 2
  y₂ : ∀ i, Y V P tag v s i 2 = Y b.W P b.t b.u s i 2
  y₃ : ∀ i, Y V P tag v s i 3 = Y b.W P b.t b.u s i 3
  y₄ : ∀ i, Y V P tag v s i 4 = Y b.W P b.t b.u s i 4

namespace SameJets
variable {V tag v s} {b : Leading ι n s} (e : SameJets V tag v s b)
include e

omit [Fintype ι] in
lemma quad_eq (i) : quadField V P tag v s i = quadField b.W P b.t b.u s i := by
  rw [← Y_two,← Y_two,e.y₂]

omit [Fintype ι] in
lemma term_eq : termTwo V P tag v s = termTwo b.W P b.t b.u s := by
  funext X
  rw [termTwo,termTwo,e.u₁,e.u₂]

lemma mean_eq (i) : meanResponse V P tag v s i = meanResponse b.W P b.t b.u s i := by
  simp only [meanResponse,firstTwo,vacuumTwo,base,e.u₁,e.term_eq,e.y₂,e.y₃,e.y₄,e.quad_eq]

lemma pair_eq (i k) : pairResponse V P tag v s i k = pairResponse b.W P b.t b.u s i k := by
  simp only [pairResponse,bothTwo,vacuumTwo,e.u₁,e.term_eq,e.y₂,e.y₃,e.y₄,
    e.mean_eq,base,e.quad_eq]
end SameJets

namespace Leading
variable (b : Leading ι n s)

def weak (η : ℝ) := RootError.Change b.u b.w (fun _ => 0) 0 η

def Separated (b : Leading ι 2 s) (η r : ℝ) : Prop :=
  ∃ (X : Type) (_d : PseudoMetricSpace X) (p : ι → X)
    (L : b.Index → Finset X) (D : b.Index → ℝ) (ρ : ℝ),
    0 ≤ ρ ∧ (∀ a, 0 ≤ D a) ∧ (∀ a, ∀ x ∈ b.W.S a, p x ∈ L a) ∧
    (∀ a, ∀ y ∈ L a, ∀ z ∈ L a, dist y z ≤ D a) ∧
    RootError.Change b.u b.w D ρ η ∧ r ≤ ρ * dist (p (b.j 1)) (p (b.j 0))

end Leading
#print axioms SameJets.pair_eq
end YMCS.Curvature.Jet
end
