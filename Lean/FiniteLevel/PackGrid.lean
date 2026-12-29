import PackNewton
/-!
# Extrapolation of the compressed exterior sum on a real interval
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

def slots (r : ℕ) := min (limit r (r+1)) (terms r r)

def hops (r : ℕ) := 3 * slots r

def loss (r : ℕ) (B : ℝ) :=
  3^(hops r) * (B^(r+1) + (2*B+2)^r) + (2*B+2)^r

lemma hops_pos (hr : 0 < r) : 0 < hops r := by
  unfold hops slots limit terms
  positivity

lemma extend_atoms (hr : 0 < r) (a : 0 < B) (he : 0 ≤ ε)
    (f : ℝ → ℝ) (h : ∀ v : ℝ, 0 < v → expansion (slots r) (fun j : ℕ => f (B+v*j)))
    (seed : ∀ x ∈ Set.Icc B (2*B), |f x| ≤ ε)
    (l : 2*B < x) (u : x ≤ 4*B) :
    |f x| ≤ 3^(hops r)*ε := by
  let v := (x-B)/(hops r:ℝ)
  have d : (0:ℝ) < hops r := by exact_mod_cast hops_pos hr
  have e : 0 < v := div_pos (by linarith) d
  have q : B+v*(hops r:ℝ) = x := by unfold v; rw [div_mul_cancel₀ _ d.ne']; ring
  have w (j : ℕ) (hj : j < slots r) : |f (B+v*j)| ≤ ε := by
    have t : 3*(j:ℝ) ≤ (hops r:ℝ) := by
      exact_mod_cast (show 3*j ≤ hops r by unfold hops; omega)
    apply seed
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    linarith only [u,q,mul_le_mul_of_nonneg_left t e.le]
  simpa only [q] using (h v e).bound he w (hops r)

theorem extend_poly (hr : 0 < r) (a : 0 < B) (he : 0 ≤ ε)
    (P : ℝ → ℕ → ℝ) (b : ℕ → Fin r → ℝ) (g : ∀ i j, b i j ∈ Set.Icc (0:ℝ) 1)
    (cmp : ∀ x ∈ Set.Icc B (4*B), ∀ i : ℕ, 0 < i → i ≤ r+1 →
      |P x i| ≤ B ∧ |∑ j, b i j ^ x| ≤ B ∧ |P x i - ∑ j, b i j ^ x| ≤ ε)
    (seed : ∀ x ∈ Set.Icc B (2*B), |coefficient (P x) (r+1)| ≤ B^(r+1)*ε)
    (l : 2*B < x) (u : x ≤ 4*B) :
    |coefficient (P x) (r+1)| ≤ loss r B*ε := by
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
      expansion (slots r) (fun j : ℕ => f (B+v*j)) :=
    by
      unfold slots
      rcases le_total (limit r (r+1)) (terms r r) with u|u
      · rw [min_eq_left u]
        exact collected b g a hv
      rw [min_eq_right u]
      exact coefficient_nodes (fun j : ℕ => Q (B+v*j)) fun i _ _ => truncated_nodes b g a hv i
  have z := extend_atoms hr a (by positivity) f t e l u
  have q := abs_sub_le (coefficient (P x) (r+1)) (f x) 0
  rw [sub_zero,sub_zero] at q
  unfold loss
  linarith only [q,z,err x ⟨by linarith,u⟩]

#print axioms hops_pos
#print axioms extend_atoms
#print axioms extend_poly
end Pack
end YMCS.Marked.FiniteLevel.ThinDisk
