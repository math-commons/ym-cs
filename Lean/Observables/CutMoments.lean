import CutOperatorGrid

/-!
# A trace bound for the few retained layers and a norm bound for the rest
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace


variable {x a : ℕ → ℝ} {B D c q : ℝ} {n : ℕ}

def restCost (B D c q : ℝ) : ℕ → ℝ
  | 0 => B
  | n+1 => q^(n+1)*D + c*restCost B D c q n

/-- x lists the excited weights divided by the largest weight.
Use the diagonal of the retained part in the full eigenbasis as a.
There is no assumption that the retained and discarded parts commute. -/
structure Layers (x a : ℕ → ℝ) (B D c q : ℝ) : Prop where
  nn : ∀ i, 0 ≤ x i
  high : ∀ i, x i ≤ q
  price : 0 ≤ c
  diagonal : ∀ i, 0 ≤ a i
  remainder : ∀ i, x i ≤ a i + c
  init : ∃ b ≤ B, HasSum x b
  kept : ∃ d ≤ D, HasSum a d

theorem Layers.sum (h : Layers x a B D c q) (n : ℕ) :
    ∃ b ≤ restCost B D c q n, HasSum (fun i => x i ^ (n+1)) b := by
  induction n with
  | zero => simpa [restCost] using h.init
  | succ n ih =>
    obtain ⟨b,p,w⟩ := ih
    obtain ⟨d,k,v⟩ := h.kept
    have z := (v.mul_left (q^(n+1))).add (w.mul_left c)
    have l (i : ℕ) : x i ^ (n+1+1) ≤ q^(n+1)*a i + c*x i^(n+1) := by
      rw [pow_succ' _ (n+1)]
      refine le_trans (mul_le_mul_of_nonneg_right (h.remainder i) (pow_nonneg (h.nn i) _)) ?_
      rw [add_mul,mul_comm (a i)]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (h.nn i) (h.high i) _) (h.diagonal i)) le_rfl
    have u : Summable (fun i => x i ^ (n+1+1)) :=
      Summable.of_nonneg_of_le (fun i => pow_nonneg (h.nn i) _) l z.summable
    refine ⟨_,(hasSum_le l u.hasSum z).trans ?_,u.hasSum⟩
    rw [restCost]
    exact add_le_add (mul_le_mul_of_nonneg_left k (pow_nonneg ((h.nn 0).trans (h.high 0)) _))
      (mul_le_mul_of_nonneg_left p h.price)

lemma deficit {u v : ℝ} (j : 0 ≤ u) (k : 0 ≤ v) :
    1 - (1+v) / (1+u)^2 ≤ 2*u := by
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  linarith only [k,sq_nonneg u,pow_nonneg j 3]

theorem Layers.purity (h : Layers x a B D c q) (n : ℕ) :
    1 - (1 + ∑' i, (x i ^ (n+1))^2) / (1 + ∑' i, x i ^ (n+1))^2 ≤
      2 * restCost B D c q n := by
  obtain ⟨b,p,w⟩ := h.sum n
  have l : (∑' i, x i ^ (n+1)) ≤ restCost B D c q n := w.tsum_eq.trans_le p
  exact (deficit (tsum_nonneg fun i => pow_nonneg (h.nn i) _)
    (tsum_nonneg fun i => sq_nonneg _)).trans (by gcongr)

#print axioms Layers.sum
#print axioms deficit
#print axioms Layers.purity

end YMCS.Five.Exterior.Slab.Integrated
