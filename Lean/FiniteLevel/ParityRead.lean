import ColorLimits
import WilsonCharacters
/-!
# Reading the half-period trace directly from positive sector sums
Sorting is never differentiated. Each state is bounded by its sector's
total weight at time one, including when weights coincide.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Momentum
variable {q t : ℕ} {A : Fin q → ℕ → ℝ} {X : ℕ → ℝ} {T : ℕ → Fin q}

def wave {q : ℕ} (A : Fin q → ℕ → ℝ) (t : ℕ) (m : ℤ) : ℂ :=
  ∑ s : Fin q, (A s t:ℂ) * angle q (s.val*m)

def oddList (T : ℕ → Fin q) := {i | Odd (T i).val}

lemma cell_nn (h : Partition.Tagged A X T) (p : 0 < t) (s : Fin q) :
    0 ≤ A s t := by
  rw [← h.detail s t p]
  exact tsum_nonneg (fun i => by split <;> [exact pow_nonneg (h.sort.1 i) _; exact le_rfl])

lemma below (h : Partition.Tagged A X T) (i : ℕ) : X i ≤ A (T i) 1 := by
  rw [← h.detail (T i) 1 one_pos,Partition.cellSum]
  have b := Partition.cell_summable T (T i) (h.sort.2.2 1 one_pos).summable
  simpa using b.le_tsum i (fun j _ => by split <;> [exact pow_nonneg (h.sort.1 j) _; exact le_rfl])

lemma mass (h : Partition.Tagged A X T) (p : 0 < t) :
    portion (oddList T) X t = ∑ s, if Odd s.val then A s t else 0 := by
  let g (s : Fin q) (i : ℕ) := if Odd s.val then (if T i = s then X i ^ t else 0) else 0
  have hs (s : Fin q) (_ : s ∈ univ) : Summable (g s) := by
    by_cases v : Odd s.val
    · simpa only [g,v,if_true] using Partition.cell_summable T s (h.sort.2.2 t p).summable
    simp [g,v]
  have a (s : Fin q) : (if Odd s.val then A s t else 0) = ∑' i, g s i := by
    by_cases v : Odd s.val
    · simpa only [g,v,if_true,Partition.cellSum] using (h.detail s t p).symm
    simp [v,g]
  simp_rw [a]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun i => ?_
  rw [sum_eq_single (T i)]
  · simp [g,oddList,Set.indicator]
  · intro s _ ne
    simp [g,Ne.symm ne]
  simp

lemma parity_read (h : Partition.Tagged A X T) (p : 0 < t)
    {x : ℕ} (u : 0 < x) (e : q = 2*x) :
    (wave A t x).re = (∑ s, A s t) - 2*portion (oddList T) X t := by
  rw [wave,Complex.re_sum,mass h p,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [show angle q (s.val*(x:ℤ)) = _ from e.symm ▸ parity u s.val]
  by_cases b : Odd s.val <;> simp [b]
  ring

end Momentum

#print axioms Momentum.cell_nn
#print axioms Momentum.below
#print axioms Momentum.mass
#print axioms Momentum.parity_read

end FiveBox
end YMCS.Marked.FiniteLevel
