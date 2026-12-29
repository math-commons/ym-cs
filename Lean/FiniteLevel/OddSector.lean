import OddProjection
/-!
# A bound on each individual odd sector of the initial box
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Projection
variable {s j u z M W k : ℕ}

variable {Q c n : ℕ} {b : ℝ} {f : Phase Q 1} {A : ℕ → ℝ}

lemma Recut.rearranged (D : Recut f A c M W) (e : Even M) (s : ℕ) :
    block (flow f A s) c M W =
    ∑ j ∈ range (M*W), D.weights j * (D.g.kernel s j).re := by
  have eq (u : ℕ) (p : u ∈ (range M).filter Odd) :
      ∑ z ∈ range W, flow f A s (c*(u+M*z)) =
      ∑ j ∈ range (M*W), D.weights j * (D.g.line s j u).re := by
    have h (z : ℕ) (q : z ∈ range W) :
        flow f A s (c*(u+M*z)) =
          ∑ j ∈ range (M*W), D.weights j * (D.g.value s j (u+M*z)).re := by
      have v := mem_filter.mp p
      refine D.change (v.2.add_even (e.mul_right z)) ?_ _
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_left M (Nat.succ_le_of_lt (mem_range.mp q)))
      rw [Nat.mul_succ]
      have y := mem_range.mp v.1
      omega
    rw [sum_congr rfl h,sum_comm]
    simp only [Phase.line,Complex.re_sum,mul_sum]
  rw [block,sum_congr rfl eq,sum_comm]
  simp only [Phase.kernel,Complex.re_sum,mul_sum]

lemma Recut.estimate (D : Recut f A c M (2^k)) (d : 2^k ∣ M)
    (e : Even M) (p : 0 < M) (h : Odd s)
    (v : ∑ j ∈ range (M*2^k), D.weights j ≤ b) :
    block (flow f A s) c M (2^k) ≤ 4*(M:ℝ)*b := by
  rw [D.rearranged e]
  apply le_trans _ (mul_le_mul_of_nonneg_left v (by positivity : (0:ℝ) ≤ 4*M))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_comm (4*(M:ℝ))]
  exact mul_le_mul_of_nonneg_left
    ((Complex.re_le_norm _).trans (D.g.cancel d e p h j)) (D.nn j)

lemma sector (h : Q = 2^n*2^n) (l : s < Q) (p : Odd s)
    (a : ∑ j ∈ range Q, A j ≤ b) (t : 0 ≤ b)
    (d : ∀ c M k : ℕ, 0 < c → 0 < M → Even M → 2^k ∣ M → c*(M*2^k) = Q →
      ∃ D : Recut f A c M (2^k), ∑ j ∈ range (M*2^k), D.weights j ≤ b) :
    (Q:ℝ)*A s ≤ 16*b*(2:ℝ)^n := by
  have v : Control (flow f A s) Q b := by
    intro c M k j w x y z
    obtain ⟨D,r⟩ := d c M k j w x y z
    exact D.estimate y x w p r
  have u := by_pairs v one_pos (show 1*(2^n*2^n) = Q by rw [one_mul,h])
  simp only [one_mul,← h,isolate f A l,zero_flow] at u
  linarith only [u,a,t]

lemma exclusion (h : Q = 2^n*2^n) (l : s < Q) (p : Odd s)
    (a : ∑ j ∈ range Q, A j ≤ b) (t : 0 ≤ b) (v : 64*b ≤ (2:ℝ)^n)
    (d : ∀ c M k : ℕ, 0 < c → 0 < M → Even M → 2^k ∣ M → c*(M*2^k) = Q →
      ∃ D : Recut f A c M (2^k), ∑ j ∈ range (M*2^k), D.weights j ≤ b) :
    A s ≤ 1/4 := by
  have y := sector h l p a t d
  rw [h] at y
  push_cast at y
  have z : 0 < (2:ℝ)^n := by positivity
  apply le_of_mul_le_mul_left _ (mul_pos z z)
  linarith only [y,mul_le_mul_of_nonneg_right v z.le]

end Projection

#print axioms Projection.Recut.rearranged
#print axioms Projection.Recut.estimate
#print axioms Projection.sector
#print axioms Projection.exclusion

end FiveBox
end YMCS.Marked.FiniteLevel
