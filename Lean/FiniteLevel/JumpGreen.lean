import JumpZero
/-!
# Integration by parts with the cut weight and a general continuous auxiliary sampler
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

namespace Jump
open Variance
variable {Y : Type} [TopologicalSpace Y]
variable {w : X → ℝ} {f g h : X → ℂ} {γ : ℝ}

namespace Update
variable (A : Update X Y)
variable [MeasurableSpace X] [MeasurableSpace Y]
  [CompactSpace X] [CompactSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  {ν : Measure X} {σ : Measure Y} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
def action (f g : X → ℂ) (z : X × Y) := realPair (f z.1) (A.flux g z)

omit [MeasurableSpace X] [MeasurableSpace Y] [CompactSpace X] [CompactSpace Y]
  [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] in
lemma action_cont (cf : Continuous f) (cg : Continuous g) : Continuous (A.action f g) :=
  pair_cont (cf.comp continuous_fst) (A.flux_cont cg)

lemma real_move (a z : ℂ) (r : ℝ) : realPair a ((r:ℂ)*z) = r * realPair a z := by
  rw [realPair,map_mul,Complex.conj_ofReal,mul_left_comm a,Complex.re_ofReal_mul,realPair]

omit [MeasurableSpace X] [MeasurableSpace Y] [CompactSpace X] [CompactSpace Y]
  [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] in
lemma two_actions (f g : X → ℂ) (z : X × Y) :
    A.action f g z + A.action f g (A.swap z) =
      A.rate z * realPair (A.diff f z) (A.diff g z) := by
  rw [action,action,A.flip_flux,flux,← neg_mul,← Complex.ofReal_neg,real_move,real_move]
  simp only [diff,realPair,sub_mul,Complex.sub_re]
  ring

omit [SecondCountableTopology X] in
lemma action_mean (cf : Continuous f) (cg : Continuous g) (p : ∀ x, 0 < w x) :
    (∫ z, A.action f g z ∂ν.prod σ) = bilinear ν w f (A.image σ w g) := by
  rw [integral_prod _ (continuous_int (A.action_cont cf cg)),bilinear]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← real_move,A.unweight σ p,A.pair_drift cg]
  rfl

omit [SecondCountableTopology X] in
theorem green (u : MeasurePreserving A.swap (ν.prod σ) (ν.prod σ))
    (cf : Continuous f) (cg : Continuous g) (p : ∀ x, 0 < w x) :
    2 * bilinear ν w f (A.image σ w g) =
      ∫ z, A.rate z * realPair (A.diff f z) (A.diff g z) ∂ν.prod σ := by
  have c := A.action_cont cf cg
  have d : Continuous (fun z => A.action f g (A.swap z)) := c.comp A.smooth
  have t := Momentum.rearranged u (continuous_int c)
  rw [← A.action_mean cf cg p,two_mul]
  conv_lhs => rhs; rw [← t]
  rw [← integral_add (continuous_int c) (continuous_int d)]
  exact integral_congr_ae (Eventually.of_forall (A.two_actions f g))

end Update
end Jump

#print axioms Jump.Update.action_cont
#print axioms Jump.Update.real_move
#print axioms Jump.Update.two_actions
#print axioms Jump.Update.action_mean
#print axioms Jump.Update.green

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
