import GaugePaths
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}
open Cells LatticePaths Prediction
variable (P : Grid M h) (U : Field M) {a b : Box}

open Real

def Grid.atlas (P : Grid M h) (U : Field M) : Atlas (Site M) Box where
  home := P.origin
  ref := P.ref U
  dest := nextBox M h
  back o c := (carry U o (gap M h o c))⁻¹

lemma Grid.overlap (f : flat r U) (v : (132*(h:ℝ))^2 * √(2*r) ≤ s) :
    (P.atlas U).near 4 s := by
  intro k j u y x
  obtain ⟨c,l,d⟩ := P.meet j u y x
  refine ⟨c,l,?_⟩
  let o := P.origin k x
  let a := gap M h o c
  have m : (route (P.delta k x)).Perm (route a ++ route (P.delta j x)) := by
    rw [← d]
    exact route_add _ _
  have w := permute_paths U (place M o) m f
  have cost : ((route (P.delta k x)).length:ℝ) + (route a ++ route (P.delta j x)).length ≤
      132*(h:ℝ) := by
    rw [← m.length_eq]
    linarith only [P.cost y x]
  refine le_trans ?_ v
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) cost 2) (sqrt_nonneg _))
  change op.d (P.ref U j x) ((carry U o a)⁻¹ * P.ref U k x) ≤ _
  rw [← op.left (carry U o a),← mul_assoc,mul_inv_cancel,one_mul,deq,dist_comm,← deq]
  rw [Links.join,route_end,show place M o + place M a =
    place M (nextBox M h o c) from P.travel k x c,← l] at w
  exact w

end
end YMCS.Torus.GaugeCover
