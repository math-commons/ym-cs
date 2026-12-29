import MirrorMoments
/-!
# Joint exponential weights and continuous observables supported on a spatial slice
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}

variable {c D : ℝ}
open Layer

def tilt (β : ℝ) (S : Finset (Place N)) (U : Field N) :=
    ∏ e ∈ S, exp (β/2 * mark true e U)

lemma tilt_pos (β : ℝ) (S : Finset (Place N)) (U : Field N) : 0 < tilt β S U :=
  prod_pos fun _ _ => exp_pos _

lemma tilt_cont (β : ℝ) (S : Finset (Place N)) : Continuous (tilt β S) :=
  continuous_finsetProd _ fun e _ => (continuous_const.mul (mark_cont _ e)).rexp

theorem exponential (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β) (w : Funded N β k D c)
    (L : List (Layer N i)) (S : Finset (Place N)) :
    ‖expectation β k (fun U => Layer.eval L U * (tilt β S U:ℂ))‖ ≤ exp c ^ S.card := by
  have v := envelope d p b w (a:=fun x => exp (β/2*x)) zero_lt_one (by fun_prop)
    (fun _ => (exp_pos _).le) (fun _ _ => by rw [one_mul]) L (unitSources N) S
  simpa [unitSources,Sources.eval,tilt] using v

def OnSlice (i : Axis) (z : Site N) (P : Field N → ℂ) : Prop :=
  ∀ U V : Field N, (∀ (x : Site N) (j : Axis), x i = z i → j ≠ i →
    U (x,j) = V (x,j)) → P U = P V

lemma mark_slice (i : Axis) (z : Site N) (U V : Field N)
    (h : ∀ (x : Site N) (j : Axis), x i = z i → j ≠ i → U (x,j) = V (x,j)) :
    mark true (z,i) U = mark true (z,i) V := by
  have a : i+1 ≠ i := (by decide : ∀ j : Axis, j+1 ≠ j) i
  have g : i+2 ≠ i := (by decide : ∀ j : Axis, j+2 ≠ j) i
  have u : Torus.step z (i+1) i = z i := by simp [Torus.step]
  have v : Torus.step z (i+2) i = z i := by simp [Torus.step]
  simp only [mark,↓reduceIte,face,h _ _ rfl a,h _ _ rfl g,h _ _ u g,h _ _ v a]

#print axioms tilt_pos
#print axioms tilt_cont
#print axioms exponential
#print axioms mark_slice

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
