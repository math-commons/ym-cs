import PackCode
/-!
# Weighted homogeneity of Newton recursion and the reduced exponential expansion
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Pack

variable {z : Cell r p → ℝ}

def unit (i : Cell r p) : Code r p := fun j => if j=i then 1 else 0

lemma wt_unit (i : Cell r p) : wt (unit i) = i.2.val+1 := by
  simp [wt,unit]

lemma base_unit (z : Cell r p → ℝ) (i : Cell r p) : base z (unit i) = z i := by
  simp [base,unit,apply_ite]

lemma newton_form (Q : ℕ → ℕ → ℝ) (h : ∀ i, 0 < i → i ≤ p → Form z i (fun j => Q j i))
    (n m : ℕ) (u : 0 < m) (b : n+m ≤ p) :
    Form z (n+m) (fun j => newton (Q j) n m) := by
  induction n generalizing m with
  | zero => simpa [newton] using h m u (by omega)
  | succ n ih =>
    have a := (h m u (by omega)).mul ((ih 1 one_pos (by omega)).div (n+1:ℝ))
    have v := ih (m+1) (by omega) (by omega)
    rw [show m+(n+1) = n+1+m by omega] at a
    rw [show n+(m+1) = n+1+m by omega] at v
    exact a.sub v

lemma coefficient_form {z' : Cell r (p+1) → ℝ} (Q : ℕ → ℕ → ℝ)
    (h : ∀ i, 0 < i → i ≤ p+1 → Form (p:=p+1) (r:=r) z' i (fun j => Q j i)) :
    Form z' (p+1) (fun j => coefficient (Q j) (p+1)) :=
  (newton_form Q h p 1 one_pos le_rfl).div _

theorem collected (b : ℕ → Fin r → ℝ) (g : ∀ i j, b i j ∈ Set.Icc (0:ℝ) 1)
    (a : 0 < B) (h : 0 < t) :
    expansion (limit r (r+1))
      (fun k : ℕ => coefficient (fun i => ∑ j, b i j ^ (B+t*k)) (r+1)) := by
  let w : Cell r (r+1) → ℝ := fun i => b (i.2.val+1) i.1 ^ t
  refine Form.collect (z:=w) (coefficient_form (fun k i => ∑ j, b i j ^ (B+t*k)) ?_) ?_
  · intro i u v
    let l : Fin (r+1) := ⟨i-1,by omega⟩
    have d : l.val+1 = i := Nat.sub_add_cancel u
    refine ⟨Fin r,inferInstance,fun j => b i j ^ B,fun j => unit (j,l),
      fun j => by rw [wt_unit]; exact d,?_⟩
    intro n
    dsimp only
    refine sum_congr rfl fun j _ => ?_
    rw [base_unit]
    simp only [w,d]
    rw [rpow_add_of_nonneg (g i j).1 a.le (by positivity),
      rpow_mul (g i j).1,rpow_natCast]
  intro i
  unfold w
  rw [abs_of_nonneg (rpow_nonneg (g _ _).1 _)]
  exact rpow_le_one (g _ _).1 (g _ _).2 h.le

#print axioms wt_unit
#print axioms base_unit
#print axioms newton_form
#print axioms coefficient_form
#print axioms collected
end Pack
end YMCS.Marked.FiniteLevel.ThinDisk
