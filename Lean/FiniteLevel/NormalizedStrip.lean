import TruncatedPowers
/-!
# Ordinary and translated traces with a fixed spectator
The time unit is t. Normalize every ordinary trace by the largest heat
weight for width t, raised to the area in units of t². The two indexings
allow different eigenbases and tied weights in the two spatial directions.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

structure Strip where
  z : ℕ → ℕ → ℝ
  w : Bool → ℕ → ℕ → ℝ
  g : Bool → ℕ → ℝ
  d : Bool → ℕ → ℕ → ℝ
  unit : ∀ u x, 0 < x → UnitList (w u x)
  pos : ∀ u x, 0 < x → 0 < g u x
  base : g true 1 = 1
  cut : ∀ u m x, 0 < m → 0 < x → z m x = g u x ^ m * moments (w u x) m
  flip : ∀ m x, 0 < m → 0 < x → z m x = z x m
  nn : ∀ u m x, 0 ≤ d u m x
  cool : ∀ u m x, 0 < m → 0 < x → d u m x ≤ d u 1 x ^ m
  seam : ∀ m x, 0 < m → 0 < x →
    z m (2*x) - 2 * g true (2*x)^m * d true m (2*x) =
    z x (2*m) - 2 * g true (2*m)^x * d true x (2*m)
  third : ∀ j, 0 < j → Spectator
    (fun n => z 1 (j+n) - 2 * g false (j+n) * d false 1 (j+n))

namespace Strip
variable (S : Strip) {m x r : ℕ} {ε : ℝ}

def Cheap (r : ℕ) (ε : ℝ) (x : ℕ) :=
  ∀ u, remMass (S.w u x) r ≤ ε ∧ S.d u 1 x ≤ ε

structure Window (r : ℕ) (ε : ℝ) : Prop where
  nn : 0 ≤ ε
  small : axisCost r * ε < 1
  old : ∀ x, 0 < x → x ≤ widthAt r → S.Cheap r ε x

lemma anchor (h : 0 < x) : 1 ≤ S.z 1 x := by
  rw [S.flip _ _ one_pos h,S.cut true _ _ h one_pos,S.base,one_pow,one_mul]
  exact moment_one (S.unit true _ one_pos) h

lemma minimum (u : Bool) (h : 0 < m) (p : 0 < x) : S.g u x^m ≤ S.z m x := by
  rw [S.cut u _ _ h p]
  exact le_mul_of_one_le_right (pow_pos (S.pos u _ p) _).le
    (moment_one (S.unit u _ p) h)

lemma top_le (u : Bool) (p : 0 < x) : S.g u x ≤ 1 := by
  by_contra! a
  obtain ⟨n,b⟩ := pow_unbounded_of_one_lt (mass (S.w true 1) ^ x) a
  have q := mass_one (S.unit true 1 one_pos)
  have h : 0 < n := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,pow_zero] at b
    exact (one_le_pow₀ q).not_gt b
  have z : S.z 1 n ≤ mass (S.w true 1) := by
    rw [S.flip _ _ one_pos h,S.cut true _ _ h one_pos,S.base,one_pow,one_mul]
    exact moments_upper (S.unit true _ one_pos) h
  apply b.not_ge
  have v := S.unit true n h
  calc
    _ ≤ S.z n x := S.minimum u h p
    _ = S.z x n := S.flip _ _ h p
    _ ≤ S.z 1 n ^ x := by
      rw [S.cut true _ _ p h,S.cut true _ _ one_pos h,pow_one,
          show moments (S.w true n) 1 = mass (S.w true n) by simp [moments,mass],mul_pow]
      exact mul_le_mul_of_nonneg_left (sum_power v.sum v.nn p) (pow_pos (S.pos true n h) _).le
    _ ≤ _ := pow_le_pow_left₀ (one_pos.trans_le (S.anchor h)).le z x

variable {S}
lemma Window.le_one (a : S.Window r ε) : ε ≤ 1 :=
  (le_mul_of_one_le_left a.nn (axis_lower r)).trans a.small.le

lemma Window.upper (a : S.Window r ε) (h : 0 < m) (p : 0 < x) (q : x ≤ widthAt r) :
    S.z m x ≤ (r:ℝ)+1 := by
  rw [S.cut true _ _ h p]
  have v := S.unit true _ p
  exact (mul_le_of_le_one_left (one_pos.le.trans (moment_one v h))
    (pow_le_one₀ (S.pos true _ p).le (S.top_le true p))).trans
    ((moments_upper v h).trans ((mass_split v r).trans
      (add_le_add le_rfl (((a.old x p q true).1).trans a.le_one))))

lemma Window.cap (a : S.Window r ε) (u : Bool) (h : 0 < m) (p : 0 < x)
    (q : m ≤ widthAt r) : S.g u x^m ≤ (r:ℝ)+1 := by
  apply (S.minimum u h p).trans
  rw [S.flip m x h p]
  exact a.upper p h q

end Strip

#print axioms Strip.anchor
#print axioms Strip.minimum
#print axioms Strip.top_le
#print axioms Strip.Window.le_one
#print axioms Strip.Window.upper
#print axioms Strip.Window.cap

end FiveBox
end YMCS.Marked.FiniteLevel
