import StripExtrapolate
/-!
# Rectangle comparison in the common normalization
The input interval for halved widths starts at 4(r+1).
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

def node (S : Strip) (x i : ℕ) := S.g true x * S.w true x i

lemma node_range (S : Strip) (p : 0 < x) (i : ℕ) :
    0 ≤ S.node x i ∧ S.node x i ≤ 1 :=
  ⟨mul_nonneg (S.pos true _ p).le ((S.unit true _ p).nn i),
    mul_le_one₀ (S.top_le true p) ((S.unit true _ p).nn i) (at_most (S.unit true _ p) i)⟩

lemma Window.remainder (a : S.Window r ε) (p : 0 < x) (q : x ≤ widthAt r)
    (h : 0 < m) (v : m ≤ s) :
    |S.z x s - headMass (S.node x) r s| ≤ ε^m := by
  have y := h.trans_le v
  rw [S.flip x s p y,S.cut true s x y p]
  exact (trunc_error (S.unit true _ p) y (S.pos true _ p).le (a.old x p q true).1).trans
    ((pow_le_pow_left₀ (mul_nonneg (S.pos true _ p).le a.nn)
      (mul_le_of_le_one_left a.nn (S.top_le true p)) s).trans
        (pow_le_pow_of_le_one a.nn a.le_one v))

lemma Window.odd_price (a : S.Window r ε) (u : Bool) (p : 0 < x)
    (q : x ≤ widthAt r) (h : 0 < m) (v : m ≤ s) :
    S.g u x^s * S.d u s x ≤ ε^m := by
  exact (mul_le_of_le_one_left (S.nn u s x)
    (pow_le_one₀ (S.pos u _ p).le (S.top_le u p))).trans
    ((S.cool _ _ _ (h.trans_le v) p).trans
      ((pow_le_pow_left₀ (S.nn ..) (a.old x p q u).2 _).trans
        (pow_le_pow_of_le_one a.nn a.le_one v)))

lemma Window.short_diff (a : S.Window r ε) (p : 0 < m) (q : m ≤ r+1)
    (v : m ≤ s) (b : 2*s ≤ widthAt r) :
    |S.z m (2*s) - S.z (2*m) s| ≤ 4*ε^m := by
  have t := p.trans_le v
  rw [S.flip (2*m) s (by omega) t,abs_le]
  have e := S.seam m s p t
  have u := a.odd_price true (by omega) b p le_rfl
  have w := a.odd_price true (by omega) (show 2*m ≤ widthAt r by unfold widthAt; omega) p v
  have c := mul_nonneg (pow_pos (S.pos true (2*s) (by omega)) m).le (S.nn true m (2*s))
  have d := mul_nonneg (pow_pos (S.pos true (2*m) (by omega)) s).le (S.nn true s (2*m))
  constructor <;> linarith only [e,u,w,c,d]

lemma linear_low (r : ℕ) : 16*3^(2*widthAt r) ≤ linearCost r := by
  unfold linearCost
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) r]) (by positivity)

lemma linear_one (r : ℕ) : 1 ≤ linearCost r :=
  (show (1:ℝ) ≤ 16*3^(2*widthAt r) from one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ (by norm_num))).trans (linear_low r)

lemma absorb {n : ℕ} (hn : n ≤ 2*widthAt r) (e : 0 ≤ ε) :
    3^n*(4*ε+2*ε)+2*ε ≤ linearCost r * ε := by
  have c := pow_le_pow_right₀ (show (1:ℝ) ≤ 3 by norm_num) hn
  have b := one_le_pow₀ (show (1:ℝ) ≤ 3 by norm_num) (n:=n)
  have k : 3^n*6+2 ≤ linearCost r := by linarith only [linear_low r,c,b]
  linarith only [mul_le_mul_of_nonneg_right k e]

theorem Window.rectangle (a : S.Window r ε) (p : 0 < m) (q : m ≤ r+1)
    (b : widthAt r < 2*s) (c : s ≤ widthAt r) :
    |S.z m (2*s) - S.z (2*m) s| ≤ linearCost r * ε^m := by
  let L := 4*(r+1)
  have j : L ≤ s := by unfold widthAt at b; unfold L; omega
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le j
  have v : 2*m ≤ widthAt r := by unfold widthAt; omega
  have h : 0 < 2*m := by omega
  have u (i : ℕ) : |S.node m i ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (S.node_range p i).1 (S.node_range p i).2
  have w (i : ℕ) : |S.node (2*m) i| ≤ 1 := by
    rw [abs_of_nonneg (S.node_range h i).1]
    exact (S.node_range h i).2
  refine (transport (r:=r) (L:=L) (fun x => S.z m (2*x)) (fun x => S.z (2*m) x)
    _ _ u w (pow_nonneg a.nn m) (show 0 ≤ 4*ε^m from mul_nonneg (by norm_num) (pow_nonneg a.nn _))
    ?_ ?_ ?_ n).trans (absorb (by omega) (pow_nonneg a.nn _))
  · intro i
    simp only [headMass,power,← pow_mul]
    exact a.remainder p (by omega) p (by unfold L; omega)
  · intro i
    exact a.remainder h v p (by unfold L; omega)
  intro i k
  exact a.short_diff p q (by unfold L; omega) (by unfold L widthAt; omega)

end Strip

#print axioms Strip.node_range
#print axioms Strip.Window.remainder
#print axioms Strip.Window.odd_price
#print axioms Strip.Window.short_diff
#print axioms Strip.linear_low
#print axioms Strip.linear_one
#print axioms Strip.absorb
#print axioms Strip.Window.rectangle

end FiveBox
end YMCS.Marked.FiniteLevel
