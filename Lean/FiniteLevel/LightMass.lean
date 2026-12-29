import LargeGrid
/-!
# Three absolute power readings control all light and omitted modes
No label is assigned to any member of the low band. Its splitting is allowed.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset Torus.ShortTrace
variable {Z w : ℕ → ℝ} {B : ℝ} {r : ℕ}

/-- A nonnegative polynomial majorant for the heavy-state indicator. -/
def countPoly (s : ℝ) := 2*s-s^2+2*(s*(s-1)^2)

lemma poly_nn {s : ℝ} (q : 0 ≤ s) : 0 ≤ countPoly s := by
  unfold countPoly
  nlinarith only [q,mul_nonneg q (sq_nonneg (s-5/4))]

lemma poly_heavy {s : ℝ} (q : 1/2 ≤ s) : 1 ≤ countPoly s := by
  unfold countPoly
  nlinarith only [mul_nonneg (sub_nonneg.mpr q) (sq_nonneg (s-1))]

lemma poly_sum (h : Padded Z w) (d : ThreeNear Z B tiny) :
    HasSum (fun i => countPoly (w i))
      (2*Z 1-Z 2+2*(Z 3-2*Z 2+Z 1)) := by
  exact (((Stress.padded_linear h).mul_left 2).sub (h.2.2 2 two_pos)).add
    ((small_defect h d).1.mul_left 2)

theorem omitted_light (h : Padded Z w) (d : ThreeNear Z B tiny)
    (g : B ≤ (r:ℝ)+1/8) (i : ℕ) : w (i+r) < 1/2 := by
  by_contra! a
  have z := poly_sum h d
  have u : (r:ℝ)+1 ≤ 2*Z 1-Z 2+2*(Z 3-2*Z 2+Z 1) := by
    calc
      _ = ∑ _j ∈ range (r+1), (1:ℝ) := by simp
      _ ≤ ∑ j ∈ range (r+1), countPoly (w j) := by
        apply sum_le_sum
        intro j q
        have := mem_range.mp q
        exact poly_heavy (a.trans (h.2.1 (by omega)))
      _ ≤ _ := (z.summable.sum_le_tsum _ (fun j _ => poly_nn (h.1 j))).trans_eq z.tsum_eq
  have y := (small_defect h d).2
  have v := (abs_le.mp d.1).2
  have t := (abs_le.mp d.2.1).1
  unfold tiny at y v t
  linarith only [u,v,t,y,g]

theorem heavy_top (h : Padded Z w) (d : ThreeNear Z B tiny) (g : 1/2 ≤ B) :
    1/2 ≤ w 0 := by
  by_contra! a
  have s : Z 2 ≤ (1/2)*Z 1 := by
    apply hasSum_le _ (h.2.2 2 two_pos) ((Stress.padded_linear h).mul_left (1/2))
    intro i
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((h.2.1 (Nat.zero_le i)).trans a.le) (h.1 i)
  have v := (abs_le.mp d.1).2
  have t := (abs_le.mp d.2.1).1
  unfold tiny at v t
  linarith only [v,t,g,s]

lemma light_term {s : ℝ} (v : 0 ≤ s) (b : s ≤ 1/2) :
    s ≤ 4 * (s*(s-1)^2) := by
  have h : 1/4 ≤ (s-1)^2 := by nlinarith only [b,sq_nonneg (s-1/2)]
  linarith only [mul_le_mul_of_nonneg_left h v]

theorem tail_small (h : Padded Z w) (d : ThreeNear Z B tiny) (g : B ≤ (r:ℝ)+1/8) :
    (∑' i, w (i+r)) ≤ 16*tiny := by
  obtain ⟨v,u⟩ := small_defect h d
  have y := (summable_nat_add_iff r).mpr (Stress.padded_linear h).summable
  rw [show 16*tiny = 4*(4*tiny) by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 4))
  rw [← (v.mul_left 4).tsum_eq]
  exact Summable.tsum_le_tsum_of_inj (fun i => i+r) (fun _ _ k => Nat.add_right_cancel k)
    (fun j _ => mul_nonneg (by norm_num) (mul_nonneg (h.1 _) (sq_nonneg _)))
    (fun i => light_term (h.1 _) (omitted_light h d g i).le) y (v.mul_left 4).summable

theorem subset_small (h : Padded Z w) (d : ThreeNear Z B tiny)
    {I : Set ℕ} (g : ∀ i ∈ I, w i ≤ 1/2) :
    (∑' i, I.indicator w i) ≤ 16*tiny := by
  obtain ⟨v,u⟩ := small_defect h d
  have y := (Stress.padded_linear h).summable.indicator I
  have e (i : ℕ) : I.indicator w i ≤ 4*(w i*(w i-1)^2) := by
    by_cases q : i ∈ I
    · rw [Set.indicator_of_mem q]; exact light_term (h.1 _) (g i q)
    rw [Set.indicator_of_notMem q]
    exact mul_nonneg (by norm_num) (mul_nonneg (h.1 _) (sq_nonneg _))
  exact (y.tsum_le_tsum e (v.mul_left 4).summable).trans
    ((v.mul_left 4).tsum_eq.trans_le (by linarith only [u]))

#print axioms poly_nn
#print axioms poly_heavy
#print axioms poly_sum
#print axioms omitted_light
#print axioms heavy_top
#print axioms light_term
#print axioms tail_small
#print axioms subset_small

end FiveBox
end YMCS.Marked.FiniteLevel
