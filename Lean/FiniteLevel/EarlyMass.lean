import CutCross
/-!
# Restoring a shorter time using a rough first-moment bound
The first d terms admit a tangent majorant. A split at 1/n
converts a fourth-moment tail into a second-moment tail.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.ShortTrace ConvexMesh
namespace SingleCut

variable {Z w : ℕ → ℝ} {d k n : ℕ} {a : ℝ}

lemma sample (h : Padded Z w) (p : 0 < k) :
    Padded (fun i => Z (k*i)) (fun i => w i^k) := by
  refine ⟨fun i => pow_nonneg (h.1 i) k,
    fun _ j e => pow_le_pow_left₀ (h.1 j) (h.2.1 e) k,?_⟩
  intro i v
  simp only [← pow_mul]
  exact h.2.2 _ (Nat.mul_pos p v)

lemma split {x : ℝ} (p : 0 ≤ x) (q : 0 < n) :
    x^2 ≤ (1/(n:ℝ))*x + (n:ℝ)^2*x^4 := by
  have v : (0:ℝ) < n := Nat.cast_pos.mpr q
  rcases le_total x (1/n) with h|h
  · rw [sq x]
    exact (mul_le_mul_of_nonneg_right h p).trans (le_add_of_nonneg_right (by positivity))
  have w := one_le_pow₀ ((div_le_iff₀' v).mp h) (n:=2)
  have e := mul_le_mul_of_nonneg_right w (sq_nonneg x)
  linarith only [e,show 0 ≤ (1/(n:ℝ))*x by positivity]

lemma restored_tail (h : Padded Z w) (q : 0 < n)
    (u : (∑' i, w (i+d)^4) ≤ a) :
    (∑' i, w (i+d)^2) ≤ 1/(n:ℝ) * Z 1 + (n:ℝ)^2*a := by
  have r := Stress.padded_linear h
  have r₁ := (summable_nat_add_iff d).mpr r.summable
  have r₂ := (summable_nat_add_iff d).mpr (h.2.2 2 two_pos).summable
  have r₄ := (summable_nat_add_iff d).mpr (h.2.2 4 (by decide)).summable
  have t := ((r₁.hasSum.mul_left (1/(n:ℝ))).add (r₄.hasSum.mul_left ((n:ℝ)^2)))
  have z := hasSum_le (fun i => split (h.1 (i+d)) q) r₂.hasSum t
  have o : (∑' i, w (i+d)) ≤ Z 1 := by
    have x := r.summable.sum_add_tsum_nat_add d
    rw [r.tsum_eq] at x
    linarith only [x,sum_nonneg (s:=range d) (f:=w) (fun i _ => h.1 i)]
  exact z.trans (add_le_add (mul_le_mul_of_nonneg_left o (by positivity))
    (mul_le_mul_of_nonneg_left u (sq_nonneg _)))

lemma restored_top (h : Padded Z w) (d : ℕ) :
    2 * (∑ i ∈ range d, w i^2) ≤ d+Z 4 := by
  have r := h.2.2 4 (by decide)
  calc
    _ ≤ ∑ i ∈ range d, (1+w i^4) := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => by nlinarith only [sq_nonneg (w i^2-1)]
    _ ≤ (d:ℝ) + Z 4 := by
      rw [sum_add_distrib,show ∑ _i ∈ range d, (1:ℝ) = d by simp]
      exact add_le_add le_rfl ((r.summable.sum_le_tsum _ (fun i _ => by positivity)).trans_eq r.tsum_eq)

end SingleCut

#print axioms SingleCut.sample
#print axioms SingleCut.split
#print axioms SingleCut.restored_tail
#print axioms SingleCut.restored_top

end FiveBox
end YMCS.Marked.FiniteLevel
