import ExteriorNodes
import ExteriorError
/-! Uniform extrapolation across real lengths from an interval. We use
a slightly larger term count and remove the need for grid closure. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {w : ℕ → ℝ} {s : Finset ℕ} {i m : ℕ}

variable {B : ℝ}

def stride (r : ℕ) := 3 * terms r r

def grow (r : ℕ) (B : ℝ) :=
  3^(stride r) * (B^(r+1) + (2*B+2)^r) + (2*B+2)^r

lemma stride_pos (hr : 0 < r) : 0 < stride r := by
  unfold stride terms
  positivity

lemma truncated_nodes (b : ℕ → Fin r → ℝ) (g : ∀ i j, b i j ∈ Set.Icc (0:ℝ) 1)
    (a : 0 < B) {v : ℝ} (h : 0 < v) (i : ℕ) :
    expansion r (fun j : ℕ => ∑ l, b i l ^ (B+v*j)) := by
  refine ⟨Fin r,inferInstance,fun l => b i l ^ B,fun l => b i l ^ v,by simp,?_,?_⟩
  · intro j
    rw [abs_of_nonneg (rpow_nonneg (g i j).1 _)]
    exact rpow_le_one (g i j).1 (g i j).2 h.le
  intro n
  refine sum_congr rfl fun j _ => ?_
  rw [rpow_add_of_nonneg (g i j).1 a.le (by positivity),
    rpow_mul (g i j).1,rpow_natCast]

lemma extend_atoms (hr : 0 < r) (a : 0 < B) (he : 0 ≤ ε)
    (f : ℝ → ℝ) (h : ∀ v : ℝ, 0 < v → expansion (terms r r) (fun j : ℕ => f (B+v*j)))
    (seed : ∀ x ∈ Set.Icc B (2*B), |f x| ≤ ε)
    (l : 2*B < x) (u : x ≤ 4*B) :
    |f x| ≤ 3^(stride r)*ε := by
  let v := (x-B)/(stride r:ℝ)
  have d : (0:ℝ) < stride r := by exact_mod_cast stride_pos hr
  have e : 0 < v := div_pos (by linarith) d
  have q : B+v*(stride r:ℝ) = x := by unfold v; rw [div_mul_cancel₀ _ d.ne']; ring
  have w (j : ℕ) (hj : j < terms r r) : |f (B+v*j)| ≤ ε := by
    have t : 3*(j:ℝ) ≤ (stride r:ℝ) := by
      exact_mod_cast (show 3*j ≤ stride r by unfold stride; omega)
    apply seed
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    linarith only [u,q,mul_le_mul_of_nonneg_left t e.le]
  simpa only [q] using (h v e).bound he w (stride r)

theorem extend_poly (hr : 0 < r) (a : 0 < B) (he : 0 ≤ ε)
    (P : ℝ → ℕ → ℝ) (b : ℕ → Fin r → ℝ) (g : ∀ i j, b i j ∈ Set.Icc (0:ℝ) 1)
    (cmp : ∀ x ∈ Set.Icc B (4*B), ∀ i : ℕ, 0 < i → i ≤ r+1 →
      |P x i| ≤ B ∧ |∑ j, b i j ^ x| ≤ B ∧ |P x i - ∑ j, b i j ^ x| ≤ ε)
    (seed : ∀ x ∈ Set.Icc B (2*B), |coefficient (P x) (r+1)| ≤ B^(r+1)*ε)
    (l : 2*B < x) (u : x ≤ 4*B) :
    |coefficient (P x) (r+1)| ≤ grow r B*ε := by
  let Q (s : ℝ) (i : ℕ) := ∑ j, b i j ^ s
  let f := fun s => coefficient (Q s) (r+1)
  have err (s : ℝ) (hs : s ∈ Set.Icc B (4*B)) :
      |coefficient (P s) (r+1) - f s| ≤ (2*B+2)^r * ε :=
    coefficient_error a.le _ (cmp s hs)
  have e (s : ℝ) (hs : s ∈ Set.Icc B (2*B)) :
      |f s| ≤ (B^(r+1)+(2*B+2)^r)*ε := by
    have q := abs_sub_le (f s) (coefficient (P s) (r+1)) 0
    rw [sub_zero,sub_zero,abs_sub_comm (f s)] at q
    linarith only [q,seed s hs,err s ⟨hs.1,by linarith [hs.2]⟩]
  have t (v : ℝ) (hv : 0 < v) :
      expansion (terms r r) (fun j : ℕ => f (B+v*j)) :=
    coefficient_nodes (fun j : ℕ => Q (B+v*j)) fun i _ _ => truncated_nodes b g a hv i
  have z := extend_atoms hr a (by positivity) f t e l u
  have q := abs_sub_le (coefficient (P x) (r+1)) (f x) 0
  rw [sub_zero,sub_zero] at q
  unfold grow
  linarith only [q,z,err x ⟨by linarith,u⟩]

end Exterior
end YMCS.Five
end
