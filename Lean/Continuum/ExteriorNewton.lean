import ExteriorStable
/-! Elementary symmetric functions from sampling without replacement.
Newton's alternating recurrence uses no cycle enumeration. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {w : ℕ → ℝ} {s : Finset ℕ} {i m : ℕ}

def elem (w : ℕ → ℝ) : ℕ → Finset ℕ → ℝ
  | 0, _ => 1
  | n+1, s => (∑ i ∈ s, w i * elem w n (s.erase i)) / (n+1:ℝ)

lemma unroll (w : ℕ → ℝ) (n : ℕ) (s : Finset ℕ) :
    ∑ i ∈ s, w i * elem w n (s.erase i) = (n+1:ℝ) * elem w (n+1) s := by
  rw [elem,mul_div_cancel₀ _ (by positivity)]

lemma elem_insert (n : ℕ) (w : ℕ → ℝ) (hi : i ∉ s) :
    elem w (n+1) (insert i s) = elem w (n+1) s + w i * elem w n s := by
  induction n generalizing s with
  | zero => simp [elem,sum_insert hi,add_comm]
  | succ n ih =>
    rw [elem,sum_insert hi,erase_insert hi]
    have u (j : ℕ) (hj : j ∈ s) :
        w j * elem w (n+1) ((insert i s).erase j) =
        w j * elem w (n+1) (s.erase j) + w i * (w j * elem w n (s.erase j)) := by
      have d : j ≠ i := ne_of_mem_of_not_mem hj hi
      rw [erase_insert_of_ne d.symm,ih (fun h => hi (mem_of_mem_erase h))]
      ring
    rw [sum_congr rfl u,sum_add_distrib,← mul_sum,unroll,unroll]
    apply (div_eq_iff (by positivity : (↑(n+1:ℕ):ℝ)+1 ≠ 0)).mpr
    push_cast
    ring

def power (w : ℕ → ℝ) (s : Finset ℕ) (m : ℕ) := ∑ i ∈ s, (w i)^m

def newton (P : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, m => P m
  | n+1, m => P m * (newton P n 1 / (n+1:ℝ)) - newton P n (m+1)

def coefficient (P : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => newton P n 1 / (n+1:ℝ)

theorem marked_newton (w : ℕ → ℝ) (s : Finset ℕ) (n m : ℕ) :
    newton (power w s) n m = ∑ i ∈ s, w i ^ m * elem w n (s.erase i) := by
  induction n generalizing m with
  | zero => simp [newton,power,elem]
  | succ n ih =>
    have a : newton (power w s) n 1 / (n+1:ℝ) = elem w (n+1) s := by
      rw [ih,elem]
      simp only [pow_one]
    rw [newton,a,ih,power,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have b := elem_insert n w (notMem_erase i s)
    rw [insert_erase hi] at b
    rw [b,pow_succ]
    ring

theorem finite_newton (w : ℕ → ℝ) (s : Finset ℕ) (p : ℕ) :
    coefficient (power w s) p = elem w p s := by
  cases p
  · rfl
  rw [coefficient,marked_newton,elem]
  simp only [pow_one]

lemma elem_nn (hw : ∀ i, 0 ≤ w i) (n : ℕ) (s : Finset ℕ) : 0 ≤ elem w n s := by
  induction n generalizing s with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [elem]
    exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (hw _) (ih _)) (by positivity)

lemma elem_mul (w : ℕ → ℝ) (a : ℝ) (n : ℕ) (s : Finset ℕ) :
    elem (fun i => a * w i) n s = a^n * elem w n s := by
  induction n generalizing s with
  | zero => simp [elem]
  | succ n ih =>
    rw [elem,elem,← mul_div_assoc,Finset.mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [ih,pow_succ]
    ring

end Exterior
end YMCS.Five
end
