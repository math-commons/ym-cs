import JumpSquare
/-!
# A single block average is the complementary projection to the heat-bath generator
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

namespace Sweep
open Jump Jump.Exchange Variance
variable (B C : Blocks Unit X)
variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
  [SecondCountableTopology X] {ν : Measure X} [IsFiniteMeasure ν]
  {w : X → ℝ} {f g : X → ℂ}
abbrev avg (ν : Measure X) (w : X → ℝ) (f : X → ℂ) :=
  B.conditionalMean ν w f ()
abbrev Valid (ν : Measure X) :=
  MeasurePreserving (B.move ()) (ν.prod ν) (ν.prod ν)

variable (cw : Continuous w) (p : ∀ x, 0 < w x) (z : 0 < ν Set.univ)

theorem generator (cf : Continuous f) :
    (B.bath cw p z).image (ν.prod Measure.count) w f =
      fun x => f x - avg B ν w f x := by
  funext x
  rw [B.generator cw p z cf]
  simp [avg]

include cw p z in
theorem smooth (cf : Continuous f) : Continuous (avg B ν w f) := by
  have t := (B.bath cw p z).image_cont (σ:=ν.prod Measure.count) cw p cf
  rw [generator B cw p z cf] at t
  convert cf.sub t using 1
  ext x
  simp

include cw p z in
theorem centered (a : Valid B ν) (cf : Continuous f) :
    (∫ x, (w x : ℂ) * (f x - avg B ν w f x) ∂ν) = 0 := by
  have t := (B.bath cw p z).centered (B.bath_law cw p z (fun _ => a)) p cf
  rw [generator B cw p z cf] at t
  exact t

include cw p z in
theorem orthogonal (a : Valid B ν) (cf : Continuous f) :
    bilinear ν w (avg B ν w f) (fun x => f x - avg B ν w f x) = 0 := by
  have t := (B.bath cw p z).green (B.bath_law cw p z (fun _ => a))
    (smooth B cw p z cf) cf p
  rw [generator B cw p z cf] at t
  have d (s : X × X × Unit) : (B.bath cw p z).diff (avg B ν w f) s = 0 := by
    rcases s with ⟨x,y,⟨⟩⟩
    exact sub_eq_zero.mpr (B.mean_same f () x y).symm
  simp only [d,realPair,zero_mul,Complex.zero_re,mul_zero,integral_zero] at t
  exact (mul_eq_zero.mp t).resolve_left (by norm_num)

end Sweep

#print axioms Sweep.generator
#print axioms Sweep.smooth
#print axioms Sweep.centered
#print axioms Sweep.orthogonal

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
