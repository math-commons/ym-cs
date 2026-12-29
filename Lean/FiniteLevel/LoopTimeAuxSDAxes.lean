import LoopTimeAuxSDPlain
/-!
# All directional hopping traces and the local sum rule
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

open Torus.Rigid WilsonFree

variable {β : ℝ} (d : EvenBox N) (b : 1 ≤ β) (k : ℕ)
include d b

lemma plain_equation (z : Site N) :
    2 * plain β k (scalarAt z) - ∑ i, plain β k (axialAt z i) = 4 := by
  obtain ⟨r,e⟩ := even_time d
  have a := signed_equation e β k (f:=fun _ _ => 1) (fun _ => continuous_const) z
  have h : expectation β ((k+1:ℕ):ℤ) (Watch.spatial e (fun _ _ => 1)) = 1 := by
    simp only [Watch.spatial,prod_const_one,expectation,mul_one]
    exact div_self (real_norm d b (k+1)).ne'
  simp only [line_plain,h,mul_one] at a
  exact a

lemma axial_all (z : Site N) (i : Axis) : ‖plain β k (axialAt z i)‖ ≤ 24 := by
  have h {M : Shape} (v : EvenBox M) (x : Site M) : ‖plain β k (axialAt x 2)‖ ≤ 24 := by
    obtain ⟨r,e⟩ := even_time v
    rw [← line_plain e]
    exact temporal_bound e v b k (fun _ => continuous_const) (fun _ _ => by simp) _
  have w : EvenBox (N ∘ cycle) := fun j => d (cycle j)
  obtain ⟨x,rfl⟩ := (Rigid.turn cycle N).surjective z
  obtain ⟨y,rfl⟩ := (Rigid.turn cycle (N ∘ cycle)).surjective x
  have tri : i=cycle (cycle 2) ∨ i=cycle 2 ∨ i=2 := by fin_cases i <;> decide
  rcases tri with rfl|rfl|rfl
  · rw [← axial_rotate,← axial_rotate]
    exact h (fun j => w (cycle j)) y
  · rw [← axial_rotate]
    exact h w _
  exact h d _

end Aux
end Charge

#print axioms Charge.Aux.plain_equation
#print axioms Charge.Aux.axial_all

end YMCS.Torus.WilsonLoop.Time
