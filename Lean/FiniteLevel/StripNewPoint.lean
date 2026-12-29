import StripMove
/-!
# Counting and both odd estimates on an enlarged rectangle
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Strip
variable {S : Strip} {r m x s : ℕ} {ε : ℝ}

lemma Window.tail_scale (a : S.Window r ε) (u : Bool) (b : widthAt r < 2*s)
    (c : s ≤ widthAt r) :
    S.g u (2*s) * remMass (S.w u (2*s)) r ≤ 4*((r:ℝ)+1)*linearCost r * ε := by
  have h : 0 < s := by omega
  let v := fun i => S.node s i ^ 2
  have e := a.nn
  have y := linear_one r
  have k (m : ℕ) (p : 0 < m) (q : m ≤ r+1) :
      |S.g u (2*s)^m * moments (S.w u (2*s)) m - headMass v r m| ≤ (2*linearCost r*ε)^m := by
    rw [← S.cut u _ _ p (by omega)]
    have z : |S.z (2*m) s - headMass v r m| ≤ ε^m := by
      simp only [v,headMass,power,← pow_mul]
      rw [S.flip (2*m) s (by omega) h]
      exact a.remainder h c p (by omega)
    have t := a.rectangle p q b c
    rw [mul_pow (2*linearCost r)]
    refine (abs_sub_le _ (S.z (2*m) s) _).trans ((add_le_add t z).trans ?_)
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right
      ((show linearCost r + 1 ≤ 2*linearCost r by linarith).trans
        (le_self_pow₀ (by linarith) p.ne')) (pow_nonneg e _)
  have w := normalized_compare (S.unit u (2*s) (by omega)) (S.pos u _ (by omega))
    (by have := one_pos.trans_le y; positivity) v k
  linarith only [w]

lemma Window.along (a : S.Window r ε) (b : widthAt r < 2*s) (c : s ≤ widthAt r) :
    2*S.g true (2*s) * S.d true 1 (2*s) ≤ 3*linearCost r * ε := by
  have p : 0 < s := by omega
  have e := S.seam 1 s one_pos p
  rw [pow_one,← S.flip (2*1) s (by omega) p] at e
  have h := a.odd_price true (by decide : 0 < 2*1) (by unfold widthAt; omega) one_pos p
  have k := (abs_le.mp (a.rectangle one_pos (by omega) b c)).2
  rw [pow_one] at k h
  linarith only [k,h,e,le_mul_of_one_le_left a.nn (linear_one r)]

lemma Window.across (a : S.Window r ε) (b : widthAt r < 2*s) (c : s ≤ widthAt r) :
    2*S.g false (2*s) * S.d false 1 (2*s) ≤ linearCost r * ε := by
  let P := fun x => S.z 1 x - 2*S.g false x * S.d false 1 x
  let L := 8*(r+1)
  have l : 0 < L := by unfold L; omega
  have j : L ≤ 2*s := by unfold widthAt at b; unfold L; omega
  let n := 2*s-L
  have t : L+n = 2*s := Nat.add_sub_of_le j
  have k (i : ℕ) (p : i < 2*r) : |S.z 1 (L+i) - P (L+i)| ≤ 2*ε := by
    have h : L+i ≤ widthAt r := by unfold L widthAt; omega
    have u := a.odd_price false (by omega) h one_pos le_rfl
    rw [pow_one,pow_one] at u
    unfold P
    rw [sub_sub_cancel,abs_of_nonneg (mul_nonneg (mul_nonneg two_pos.le
      (S.pos false _ (by omega)).le) (S.nn ..))]
    linarith only [u]
  have e (i : ℕ) : |S.z 1 (L+i) - headMass (S.node 1) r (L+i)| ≤ ε := by
    simpa only [pow_one] using a.remainder one_pos (by unfold widthAt; omega)
      one_pos (show 1 ≤ L+i by omega)
  have z := transport_odd (L:=L) (S.z 1) P _ (fun i => (S.node_range one_pos i).1)
    (fun i => (S.node_range one_pos i).2) a.nn (mul_nonneg two_pos.le a.nn) e (S.third L l) k n
  rw [t] at z
  unfold P at z
  rw [sub_sub_cancel] at z
  have d := absorb (show n ≤ 2*widthAt r by omega) a.nn
  linarith only [z,d,mul_nonneg (pow_nonneg (show (0:ℝ) ≤ 3 by norm_num) n) a.nn,a.nn]

end Strip

#print axioms Strip.Window.tail_scale
#print axioms Strip.Window.along
#print axioms Strip.Window.across

end FiveBox
end YMCS.Marked.FiniteLevel
