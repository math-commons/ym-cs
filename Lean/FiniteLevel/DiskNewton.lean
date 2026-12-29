import DiskMap
/-!
# Complex extensions of Newton sums with unit bound
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Metric

def Lifts (R b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (closedBall 0 1) ∧
    (∀ z ∈ closedBall (0:ℂ) 1, ‖g z‖ ≤ b) ∧
    (∀ h : ℝ, 0 ≤ h → h < 1 → g h = (f (width R h):ℂ))

variable {f g : ℝ → ℝ}

lemma Lifts.div (a : Lifts R b f) (c : ℝ) (e : 0 < c) :
    Lifts R (b/c) (fun x => f x/c) := by
  obtain ⟨G,d,k,l⟩ := a
  refine ⟨fun z => G z / (c:ℂ),d.div_const _,fun z j => ?_,fun h i j => ?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos e]
    exact div_le_div_of_nonneg_right (k z j) e.le
  simp only [l h i j,Complex.ofReal_div]

lemma Lifts.prod (a : Lifts R 1 f) (c : Lifts R 1 g) :
    Lifts R 1 (fun x => f x*g x) := by
  obtain ⟨G,d,k,l⟩ := a
  obtain ⟨H,w,p,q⟩ := c
  refine ⟨fun z => G z*H z,d.mul w,fun z j => ?_,fun h i j => ?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (k z j)).trans (p z j)
  simp only [l h i j,q h i j,Complex.ofReal_mul]

lemma Lifts.difference (a : Lifts R 1 f) (c : Lifts R b g) :
    Lifts R (b+1) (fun x => f x-g x) := by
  obtain ⟨G,d,k,l⟩ := a
  obtain ⟨H,w,p,q⟩ := c
  refine ⟨fun z => G z-H z,d.sub w,fun z j => ?_,fun h i j => ?_⟩
  · exact (norm_sub_le _ _).trans ((add_le_add (k z j) (p z j)).trans_eq (add_comm _ _))
  simp only [l h i j,q h i j,Complex.ofReal_sub]

variable {P : ℝ → ℕ → ℝ}

theorem lifts_newton (a : ∀ m : ℕ, 0 < m → Lifts R 1 (fun x => P x m)) (n : ℕ)
    (d : 0 < m) : Lifts R ((n:ℝ)+1) (fun x => newton (P x) n m) := by
  induction n generalizing m with
  | zero => simpa only [newton,Nat.cast_zero,zero_add] using a m d
  | succ n ih =>
    have z : 0 < (n:ℝ)+1 := by positivity
    have g := (ih (m:=1) one_pos).div _ z
    rw [div_self z.ne'] at g
    simpa only [newton,Nat.cast_add,Nat.cast_one] using
      ((a m d).prod g).difference (ih (m:=m+1) (by omega))

lemma lifts_coeff (a : ∀ m : ℕ, 0 < m → Lifts R 1 (fun x => P x m)) (r : ℕ) :
    Lifts R 1 (fun x => coefficient (P x) (r+1)) := by
  have z : 0 < (r:ℝ)+1 := by positivity
  have g := (lifts_newton a r (m:=1) one_pos).div _ z
  rw [div_self z.ne'] at g
  exact g

#print axioms Lifts.div

#print axioms Lifts.prod
#print axioms Lifts.difference
#print axioms lifts_newton
#print axioms lifts_coeff

end YMCS.Marked.FiniteLevel.ThinDisk
