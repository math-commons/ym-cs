import JumpPoisson
/-!
# Continuity of the energy, Poisson image and variance through all external indices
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
variable [T2Space X]
variable {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]
  [SecondCountableTopology B] {F G : B → X → ℂ}
omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [MeasurableSpace Y]
    [CompactSpace X] [CompactSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology Y] [T2Space B] [CompactSpace B] [SecondCountableTopology B] in
lemma joint_diff (c : Continuous (Function.uncurry F)) :
    Continuous (fun z : B × X × Y => A.diff (F z.1) z.2) :=
  (c.comp (continuous_fst.prodMk continuous_snd.fst)).sub
    (c.comp (continuous_fst.prodMk (A.smooth.comp continuous_snd).fst))

omit [T2Space X] in
lemma joint_energy (c : Continuous (Function.uncurry F)) :
    Continuous (fun v => A.energy ν σ (F v)) := by
  unfold energy
  apply Continuous.div_const
  apply integrate_cont
  exact (A.cont.comp continuous_snd).mul ((A.joint_diff c).norm.pow 2)

omit [MeasurableSpace X] [BorelSpace X] in
lemma joint_image (cw : Continuous w) (p : ∀ x, 0 < w x)
    (c : Continuous (Function.uncurry G)) :
    Continuous (Function.uncurry (fun v => A.image σ w (G v))) := by
  have d : Continuous (fun z : (B × X) × Y => A.flux (G z.1.1) (z.1.2,z.2)) := by
    have a := A.joint_diff c
    have b : Continuous (fun z : (B × X) × Y => (z.1.2,z.2)) :=
      continuous_fst.snd.prodMk continuous_snd
    exact (Complex.continuous_ofReal.comp (A.cont.comp b)).mul
      (a.comp (continuous_fst.fst.prodMk b))
  have t : Continuous (fun u : B × X => A.drift σ (G u.1) u.2) := integrate_cont d
  exact t.div (Complex.continuous_ofReal.comp (cw.comp continuous_snd))
    (fun u => Complex.ofReal_ne_zero.mpr (p u.2).ne')

omit [T2Space X] in
lemma joint_spread (cw : Continuous w) (c : Continuous (Function.uncurry F)) :
    Continuous (fun v => spread ν w (F v)) := by
  have a : Continuous (fun v => ∫ x, w x * ‖F v x‖^2 ∂ν) := by
    apply integrate_cont
    exact (cw.comp continuous_snd).mul (c.norm.pow 2)
  have b : Continuous (fun v => ∫ x, (w x : ℂ) * F v x ∂ν) := by
    apply integrate_cont
    exact (Complex.continuous_ofReal.comp (cw.comp continuous_snd)).mul c
  exact (continuous_const.mul a).sub (b.norm.pow 2)

end Update
end Jump

#print axioms Jump.Update.joint_diff
#print axioms Jump.Update.joint_energy
#print axioms Jump.Update.joint_image
#print axioms Jump.Update.joint_spread

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
