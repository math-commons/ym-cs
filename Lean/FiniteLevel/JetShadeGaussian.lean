import JetShadeTangent
/-!
# The leading pair on a background is the covariance of two tangent fields
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep Torus Torus.Vacuum
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (j : Fin 2 ↪ ι) (t : α → Option (Fin 2)) (v : α → ℂ)
    (s : Spare P) (row : Row V (twice P s))

omit [LinearOrder ι] [Fintype ι] [Countable α] in
lemma tangent_field (i : Fin 2) :
    Response.Y V P t v s i 1 = F V (twice P s) t (tangentOnly V t v) i := by
  funext X
  apply tsum_congr
  intro a
  simp only [item,tangentOnly]
  by_cases e : t a = some i <;> simp [e,ite_mul]

omit [LinearOrder ι] [Fintype ι] [Countable α] in
lemma tangent_empty : density V P t (tangentOnly V t v) = fun _ => 1 := by
  funext X
  have z (a : α) : TagMoment.item V P t (tangentOnly V t v) none X a = 0 := by
    by_cases h : t a = none <;> simp [TagMoment.item,h,tangentOnly]
  simp [TagMoment.density,TagMoment.field,z]

include row in
theorem background_pair (hit : Support V j t)
    {J : Type} (a : α → J →₀ ℕ) (u : J → ℂ) (hu : ∀ j, ‖u j‖ ≤ 1)
    (hv : ∀ i, ‖TaylorLog.decorate a u v i‖ ≤ 1) :
    pairLow V P j t v s a 4 u =
      covariance (gaussian ι P)
        (Response.Y V P t (TaylorLog.decorate a u v) s 0 1)
        (Response.Y V P t (TaylorLog.decorate a u v) s 1 1) := by
  let w := TaylorLog.decorate a u v
  have b : ∀ i, ‖tangentOnly V t w i‖ ≤ 1 := by
    intro i
    rw [tangentOnly]
    split
    · exact hv i
    simp
  have h := actual_pair V P j t (tangentOnly V t w) s volume Slice.triple_dim row b hit
  refine Eq.trans (b:=∑' m, selection V P j t (tangentOnly V t w) s volume m)
    (tsum_congr fun m => ?_) (h.tsum_eq.trans ?_)
  · rw [← tangent_project V P j t w s row m,show w = TaylorLog.decorate a u v from rfl,
      decorated V P j t v s a u hu m]
  rw [tangent_empty]
  change connected (gaussian ι P) (fun _ => 1) (F _ _ _ _ _) (F _ _ _ _ _) = _
  simp only [connected,tiltMean,empty_weight,one_mul,covariance,tangent_field,w]

#print axioms background_pair
end YMCS.Curvature.Jet
end
