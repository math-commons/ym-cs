import WardDifference
/-!
# The discrete Hodge identity and the harmonic remainder
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature

variable {A : Type*} [AddCommGroup A] (u : Fin 3 → A)
variable (f g : A → ℂ) (F : Fin 3 → A → ℂ)

theorem divg_rot : divg u (rot u F) = 0 := by
  simp [divg, rot, diff_sub, diff_comm]

theorem adj_back : adj u (back u f) = 0 := by
  funext i
  fin_cases i <;> simp [adj,back,diff_comm]

theorem hodge (i : Fin 3) :
    rot u (adj u F) i + back u (divg u F) i = lap u (F i) := by
  fin_cases i <;> simp [rot, adj, back, lap, divg, diff_add, diff_sub,
    diff_comm (-u 0), diff_comm (-u 1), diff_comm (-u 2)] <;> abel

theorem hodge_sub (G : Fin 3 → A → ℂ) (i : Fin 3) :
    lap u (F i - G i) =
      rot u (adj u F - adj u G) i + back u (divg u F - divg u G) i := by
  rw [← adj_sub, ← divg_sub, hodge]
  rfl

theorem harmonic_difference (G : Fin 3 → A → ℂ)
    (h : divg u F = divg u G) (q : adj u F = adj u G) (i : Fin 3) :
    lap u (F i - G i) = 0 := by
  rw [hodge_sub, h, q, sub_self, sub_self]
  fin_cases i <;> simp [rot,back]

theorem lap_add : lap u (f + g) = lap u f + lap u g := by
  simp only [lap, divg, back, diff_add]
  abel

theorem lap_sub : lap u (f - g) = lap u f - lap u g := by
  simp only [lap, divg, back, diff_sub]
  abel

#print axioms divg_rot
#print axioms adj_back
#print axioms hodge
#print axioms hodge_sub
#print axioms harmonic_difference
#print axioms lap_add
#print axioms lap_sub

end YMCS.Curvature
