import CloverShellChargeFit
/-! The logarithmic correction per replica tends to zero on every fixed-period approach. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}

def perCopy (k : ℤ) (δ : ℝ) (r : ℕ) (o : Mesh 1) :=
  expense (beta 1 o.a) k (o.sides 2).val (o.sides 0).val (o.sides 1).val r (blocks δ o) /
    (((2*blocks δ o:ℕ):ℝ)^3)

theorem expense_vanishes (k : ℤ) (h : L ∈ sizes) (p : 0 < δ) (r : ℕ) :
    Tendsto (perCopy k δ r) (approach thermalNode L) (𝓝 0) := by
  let U := commonArm r L p
  let S := physicalArm h 2
  let A := physicalArm h 0
  let B := physicalArm h 1
  obtain ⟨_,x⟩ := arm_limit S U U U (spacing L) k
  obtain ⟨_,y⟩ := arm_limit A U S U (spacing L) k
  obtain ⟨_,z⟩ := arm_limit B U A S (spacing L) k
  have t := reciprocal L p
  have a := (((x.mul t).add y).mul t |>.add z).mul t
  simp only [mul_zero,zero_add] at a
  refine a.congr fun o => ?_
  have q := blocks_pos δ o
  dsimp only [perCopy,expense,U,S,A,B,commonArm,physicalArm,id_eq]
  have g : 0 < ((2*blocks δ o:ℕ):ℝ) := by positivity
  field_simp
  ring

lemma identity_dim (N : Shape) : dim (N 2).val (N 0).val (N 1).val = N := by
  have g (t : Axis) : Torus.Bridge.Chart.length (N t).val = N t :=
    Subtype.ext (max_eq_right (N t).pos)
  funext d
  fin_cases d
  · exact g 0
  · exact g 1
  · exact g 2

end Unpaired

end YMCS.Marked.Shell
end
