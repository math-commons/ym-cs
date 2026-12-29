import SourceDecay
/-!
# Use the same shrinking cutoff in the centering cube and in the measured correlation
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace MomentCap
open LocalDet Near Vacuum.Forest

variable {β a : ℝ} {k : ℤ} {h : ℕ+} {m n : ℕ}
def refCenter (β : ℝ) (k : ℤ) (h : ℕ+) (m : ℕ) (p : Torus.Label) :=
  regular β k (radiusAt m β) (fun U : Field (Torus.cube h) => Y β U 0 p)

def centered (a β : ℝ) (k : ℤ) (h : ℕ+) (m : ℕ) (p : Torus.Label) (v : Site N)
    (U : Field N) := (Y β U v p - refCenter β k h m p) / (a:ℂ)^3

theorem center_change (w : Ready (Torus.cube h) β k m n) (p : Torus.Label) :
    ‖refCenter β k h m p - Torus.center β k h p‖ ≤
      4 * residue (request n β) * (32768*β) :=
  w.all _ _ (Cost.Y_cost 0 p (zero_le_one.trans w.beta.le))

lemma change (w : Ready (Torus.cube h) β k m n) (b : a*β = 4) (p : Torus.Label)
    (v : Site N) : Cost (fun U => centered a β k h m p v U - Torus.Q a β k h p v U)
      (2 * residue (request n β) * (1024*β^4)) := by
  let z := (Torus.center β k h p - refCenter β k h m p) / (a:ℂ)^3
  have d : (fun U => centered a β k h m p v U - Torus.Q a β k h p v U) = fun _ => z := by
    funext U
    rw [centered,Torus.Q,← sub_div,sub_sub_sub_cancel_left]
  rw [d]
  apply (Cost.scalar N z).mono
  have u := zero_lt_one.trans w.beta
  have y : a=4/β := (eq_div_iff u.ne').mpr b
  rw [show ‖z‖ = _ from norm_div _ _,norm_sub_rev,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,y,abs_of_pos (by positivity)]
  refine (div_le_div_of_nonneg_right (center_change w p) (by positivity :
    0 ≤ (4/β)^3)).trans_eq ?_
  field_simp
  ring

lemma centered_cost (w : Ready (Torus.cube h) β k m n) (b : a*β = 4) (p : Torus.Label)
    (v : Site N) : Cost (centered a β k h m p v) (2 * (1024*β^4)) := by
  have f := (change w b p v).add (Cost.Q_cost w.even (zero_lt_one.trans w.beta) b k p v)
  simp only [sub_add_cancel] at f
  apply f.mono
  linarith only [mul_le_mul_of_nonneg_right w.close (show 0 ≤ 1024*β^4 by positivity)]

end MomentCap

end SiteCut

#print axioms SiteCut.MomentCap.center_change
#print axioms SiteCut.MomentCap.change
#print axioms SiteCut.MomentCap.centered_cost

end FiveBox
end YMCS.Marked.FiniteLevel
