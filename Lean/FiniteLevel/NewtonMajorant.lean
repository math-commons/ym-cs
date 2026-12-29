import NewtonShiftOne
/-!
# A majorant for perturbing the moments of a positive heat list
Keeping a different power of h at each moment avoids an (r+1)st root loss.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset
variable {w Q : ℕ → ℝ} {s : Finset ℕ} {i n : ℕ} {h : ℝ}

def major (h : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => a (n+1) + h*major h a n

def elementary (w : ℕ → ℝ) (s : Finset ℕ) (n : ℕ) := elem w n s

lemma major_add (h : ℝ) (w : ℕ → ℝ) (e : i ∉ s) (n : ℕ) :
    major h (elementary w (insert i s)) (n+1) =
    major h (elementary w s) (n+1) + w i * major h (elementary w s) n := by
  induction n with
  | zero =>
    simp only [major,elementary,elem_insert 0 w e, show elem w 0 s = 1 from rfl]
    ring
  | succ n ih =>
    conv_rhs => rw [major]
    rw [major,ih,elementary,elem_insert _ _ e]
    rw [major]
    unfold elementary
    ring

lemma empty_major (h : ℝ) (w : ℕ → ℝ) (n : ℕ) :
    major h (elementary w ∅) n = h^n := by
  induction n with
  | zero => simp [major]
  | succ n ih =>
    rw [major,ih,pow_succ']
    simp [elementary,elem]

lemma add_power (w Q : ℕ → ℝ) (e : i ∉ s) :
    (fun m => power w (insert i s) m + Q m) =
      includeOne (fun m => power w s m + Q m) (w i) := by
  funext m
  rw [power,sum_insert e,includeOne,power]
  ring

theorem finite_perturb (b : 0 ≤ h) (g : ∀ i, 0 ≤ w i)
    (e : ∀ j, 0 < j → j ≤ n → |Q j| ≤ h^j) (s : Finset ℕ) :
    |coefficient (fun j => power w s j + Q j) n - elem w n s| ≤
      major h (elementary w s) n - elem w n s := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [empty_major]
    cases n with
    | zero => simp [coefficient,elem]
    | succ n =>
      simp only [power,sum_empty,zero_add,elem,zero_div,sub_zero]
      exact perturb_coeff b e
  | @insert i s p ih =>
    cases n with
    | zero => simp [coefficient,major,elem]
    | succ n =>
      rw [add_power w Q p,shifted_coefficient,major_add h w p,elem_insert _ _ p]
      have t := ih (n:=n+1) e
      have u := mul_le_mul_of_nonneg_left
        (ih (n:=n) (fun j a v => e j a (by omega))) (g i)
      rw [← abs_of_nonneg (g i)] at u
      rw [← abs_mul,abs_of_nonneg (g i)] at u
      have v := abs_le.mp t
      have z := abs_le.mp u
      rw [abs_le]
      constructor <;> linarith only [v.1,v.2,z.1,z.2]

lemma major_pass (a : UnitList w) (h : ℝ) (n : ℕ) :
    Tendsto (fun j => major h (elementary w (range j)) n) atTop (𝓝 (major h (u w) n)) := by
  induction n with
  | zero => exact tendsto_const_nhds
  | succ n ih => exact (u_limit a (n+1)).add (ih.const_mul h)

lemma move_newton {A : ℕ → ℕ → ℝ} {P : ℕ → ℝ}
    (v : ∀ j, 0 < j → Tendsto (fun k => A k j) atTop (𝓝 (P j)))
    (n m : ℕ) (p : 0 < m) :
    Tendsto (fun k => newton (A k) n m) atTop (𝓝 (newton P n m)) := by
  induction n generalizing m with
  | zero => exact v m p
  | succ n ih =>
    exact ((v m p).mul ((ih 1 one_pos).div_const _)).sub (ih (m+1) (by omega))

theorem perturb (b : 0 ≤ h) (g : UnitList w)
    (e : ∀ j, 0 < j → j ≤ n → |Q j| ≤ h^j) :
    |coefficient (fun j => moments w j + Q j) n - u w n| ≤ major h (u w) n - u w n := by
  let A (k m : ℕ) := power w (range k) m + Q m
  let P (m : ℕ) := moments w m + Q m
  have a (m : ℕ) (p : 0 < m) : Tendsto (fun k => A k m) atTop (𝓝 (P m)) :=
    (powers_sum g p).hasSum.tendsto_sum_nat.add_const _
  have t : Tendsto (fun k => coefficient (A k) n) atTop (𝓝 (coefficient P n)) := by
    cases n with
    | zero => exact tendsto_const_nhds
    | succ n => exact (move_newton a n 1 one_pos).div_const _
  exact le_of_tendsto_of_tendsto' ((t.sub (u_limit g n)).abs)
    ((major_pass g h n).sub (u_limit g n)) (fun k => finite_perturb b g.nn e _)

#print axioms major_add
#print axioms empty_major
#print axioms finite_perturb
#print axioms major_pass
#print axioms move_newton
#print axioms perturb

end FiveBox
end YMCS.Marked.FiniteLevel
