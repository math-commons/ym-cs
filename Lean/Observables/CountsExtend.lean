import CountsStride

/-!
# Extrapolate the signed Newton polynomial along integer progressions
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {G : ℕ → ℕ → ℝ}
variable (V : Cuts)

def growth (r : ℕ) (B : ℝ) :=
  3^(3*size r) * (B^(r+1) + (2*B+2)^r) + (2*B+2)^r

lemma discrete_nodes (b : ℕ → Fin r → ℝ) (g : ∀ i j, b i j ∈ Set.Icc (0:ℝ) 1)
    (m : ℕ) :
    expansion r (fun j => ∑ l, b m l ^ (x+t*j)) := by
  refine ⟨Fin r,inferInstance,fun l => b m l ^ x,fun l => b m l ^ t,by simp,?_,?_⟩
  · intro j
    rw [abs_of_nonneg (pow_nonneg (g m j).1 _)]
    exact pow_le_one₀ (g m j).1 (g m j).2
  intro n
  exact sum_congr rfl fun j _ => by rw [pow_add,pow_mul]

theorem extend (i : 0 < t) (a : 0 < B) (he : 0 ≤ ε)
    (P : ℕ → ℕ → ℝ) (b : ℕ → Fin r → ℝ) (g : ∀ i j, b i j ∈ Set.Icc (0:ℝ) 1)
    (cmp : ∀ x, size r*t ≤ x → ∀ m : ℕ, 0 < m → m ≤ r+1 →
      |P x m| ≤ B ∧ |∑ j, b m j ^ x| ≤ B ∧ |P x m - ∑ j, b m j ^ x| ≤ ε)
    (seed : ∀ x, size r*t ≤ x → x ≤ 2*size r*t → |coefficient (P x) (r+1)| ≤ B^(r+1)*ε)
    (l : 2*size r*t < s) (u : s ≤ 4*size r*t) :
    |coefficient (P s) (r+1)| ≤ growth r B*ε := by
  let Q (x : ℕ) (m : ℕ) := ∑ j, b m j ^ x
  let f := fun x => coefficient (Q x) (r+1)
  have err (x : ℕ) (h : size r*t ≤ x) :
      |coefficient (P x) (r+1) - f x| ≤ (2*B+2)^r * ε :=
    coefficient_error a.le _ (cmp x h)
  have e (x : ℕ) (h : size r*t ≤ x) (k : x ≤ 2*size r*t) :
      |f x| ≤ (B^(r+1)+(2*B+2)^r)*ε := by
    have q := abs_sub_le (f x) (coefficient (P x) (r+1)) 0
    rw [sub_zero,sub_zero,abs_sub_comm (f x)] at q
    linarith only [q,seed x h k,err x h]
  have v (x : ℕ) (_ : 0 < x) :
      expansion (terms r r) (fun j : ℕ => f (x+t*j)) :=
    coefficient_nodes (fun j : ℕ => Q (x+t*j)) fun m _ _ => discrete_nodes b g m
  have y : size r*t ≤ s := (Nat.mul_le_mul_right t (Nat.le_mul_of_pos_left _
    (by decide : 0 < 2))).trans l.le
  have z := along i (size_pos r) (Nat.le_add_left ..) l u (by positivity) f v e
  have q := abs_sub_le (coefficient (P s) (r+1)) (f s) 0
  rw [sub_zero,sub_zero] at q
  unfold growth
  linarith only [q,z,err s y]

#print axioms discrete_nodes
#print axioms extend

end YMCS.Five.Exterior.Counts
