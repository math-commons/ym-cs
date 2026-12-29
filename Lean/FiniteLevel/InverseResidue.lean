import DualWinding
/-!
# One period identity covers the half cut and the rational seed
The new coefficient of the spatial period is obtained by integer
linear combination, in either direction, before changing axes.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Periods
open Lattice Torus.Bridge Chart
variable {X Y T : ℕ+} {m : ℤ}

variable {U V : ℕ+} {k : ℤ}

lemma period_convert {d u h t x : ℤ}
    (c : Int.ModEq d (u*h) 1) (a : (X.val:ℤ) = d*U.val) (b : (V.val:ℤ) = d*T.val)
    (g : Period T X (u*U.val) t x) : Period U V (h*T.val) x t := by
  obtain ⟨i,j,e,f⟩ := g
  obtain ⟨s,z⟩ := Int.modEq_iff_dvd.mp c
  refine ⟨u*i+d*j,s*i-h*j,?_,?_⟩
  · rw [f,a]
    ring
  rw [e,b]
  linear_combination i * T.val * z

theorem dual_of_inverse {d u h : ℤ} (c : Int.ModEq d (u*h) 1)
    (a : (X.val:ℤ) = d*U.val) (b : (V.val:ℤ) = d*T.val) :
    Dual T X (u*U.val) U V (h*T.val) := by
  have z : Int.ModEq d (h*u) 1 := by rwa [mul_comm]
  exact fun _ _ => ⟨period_convert c a b,period_convert z b a⟩

variable {L : ℕ}

lemma scaled {d u t x : ℕ} {h : ℤ} (b : 0 < L) (p : 0 < t) (s : 0 < x)
    (v : 0 < d) (c : Int.ModEq (d:ℤ) ((u:ℤ)*h) 1)
    (β : ℝ) (j r y : ℕ) :
    shifted β j r L t (d*x) y (u*(x:ℤ)) = shifted β j r L x (d*t) y (h*(t:ℤ)) := by
  unfold shifted
  have a (z : ℕ) (e : 0 < z) :
      ((Chart.length (d*z*L)).val:ℤ) = (d:ℤ)*(Chart.length (z*L)).val := by
    rw [ShortTrace.length_val (Nat.mul_pos (Nat.mul_pos v e) b),
        ShortTrace.length_val (Nat.mul_pos e b),Nat.mul_assoc,Nat.cast_mul]
  have g := dual_of_inverse c (a _ s) (a _ p)
  have z := g.read β j r (Chart.length (y*L))
  rwa [ShortTrace.length_val (Nat.mul_pos s b),ShortTrace.length_val (Nat.mul_pos p b),
    Nat.cast_mul,Nat.cast_mul,← mul_assoc,← mul_assoc] at z

end Periods

#print axioms Periods.period_convert
#print axioms Periods.dual_of_inverse
#print axioms Periods.scaled

end FiveBox
end YMCS.Marked.FiniteLevel
