import PrimedCube
/-!
# From five Wilson logs to a polynomial grid of ordinary three-moment estimates
All the grid estimates are at the original cutoff, before any volume iteration.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

variable {r x y z : ℕ} {F : Logs} {u : ℝ}

def growAt (m : ℕ) (u : ℝ) := 8*(m:ℝ)^2*u
lemma grows (p : 0 < x) (b : 0 ≤ u) : u ≤ growAt x u := by
  have h : 1 ≤ (x:ℝ) := by exact_mod_cast p
  exact le_mul_of_one_le_left b (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h))

lemma extend_line (a : PowerLines F) (p : 0 < x) (q : 0 < y) (t : 0 < z)
    (b : growAt x u ≤ tiny)
    (v : ∀ i : ℕ, Small i → |primed F (i,y,z) - exp (offset F)| ≤ u) :
    |primed F (x,y,z) - exp (offset F)| ≤ growAt x u := by
  obtain ⟨w,h⟩ := a _ _ q t
  have g : ThreeNear (fun i => primed F (i,y,z)) (exp (offset F)) u :=
    ⟨v 1 ⟨by decide,by decide⟩,v 2 twoSmall,v 3 ⟨by decide,by decide⟩⟩
  refine line_control h g p ?_
  unfold growAt tiny at b
  linarith only [b]

def Region (r x y z : ℕ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x*y*z ≤ 3*spanAt r^2

lemma afford (a : Region r x y z) :
    growAt x (growAt z (growAt y (baseError r))) ≤ tiny := by
  have v : (x:ℝ)*y*z ≤ 3*(spanAt r:ℝ)^2 := by exact_mod_cast a.2.2.2
  refine le_trans ?_ (box_budget r)
  have h := pow_le_pow_left₀ (by positivity) v 2
  have q := mul_le_mul_of_nonneg_right h (base_pos r).le
  unfold growAt
  linarith only [q]

def GridNear (F : Logs) (r : ℕ) :=
  ∀ x y z, Region r x y z → |primed F (x,y,z) - exp (offset F)| ≤ tiny

theorem grid_near (a : Fit F r) (c : CyclicLogs F) (b : PowerLines F) : GridNear F r := by
  intro x y z h
  have full := afford h
  obtain ⟨p,q,t,_⟩ := h
  have m := (base_pos r).le
  have n := m.trans (grows q m)
  have j := n.trans (grows t n)
  have mid := (grows p j).trans full
  have low := (grows t n).trans mid
  refine (extend_line b p q t full ?_).trans full
  intro i u
  rw [primed_turn c u.pos q t]
  apply extend_line b t u.pos q mid
  intro d v
  rw [primed_turn c v.pos u.pos q]
  apply extend_line b q v.pos u.pos low
  exact fun w e => prime_cube a c b e v u

theorem Schedule.fit_grid {B : Schedule} {l j : ℕ} (a : Fit (B.logs l j) r) :
    1/2 ≤ exp (offset (B.logs l j)) ∧ GridNear (B.logs l j) r :=
  ⟨count_lower a (B.rotation l j) (B.power_lines l j),
    grid_near a (B.rotation l j) (B.power_lines l j)⟩

lemma grid_three (h : GridNear F r) (i : 0 < x) (j : 0 < y) (b : x*y ≤ spanAt r^2) :
    ThreeNear (fun t => primed F (t,x,y)) (exp (offset F)) tiny := by
  have g (t : ℕ) (t₁ : 0 < t) (t₂ : t ≤ 3) : Region r t x y :=
    ⟨t₁,i,j,by rw [Nat.mul_assoc]; exact Nat.mul_le_mul t₂ b⟩
  exact ⟨h 1 _ _ (g 1 one_pos (by decide)),h 2 _ _ (g 2 two_pos (by decide)),
    h 3 _ _ (g 3 (by decide) le_rfl)⟩

#print axioms grows
#print axioms extend_line
#print axioms afford
#print axioms grid_near
#print axioms Schedule.fit_grid
#print axioms grid_three

end FiveBox
end YMCS.Marked.FiniteLevel
