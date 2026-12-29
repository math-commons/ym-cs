import WilsonRidgeBand
/-!
# A discrete secant bound using all strides
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

variable {S : ℕ} {v : ℤ → ℝ} {θ : ℝ}


variable {δ : ℝ} {x d : ℤ}

lemma Cool.segment (p : Cool S θ v) (n : ℕ)
    (h : ∀ k : ℕ, k ≤ n → 0 ≤ x+k*d ∧ x+k*d < S) :
    n * (v (x+d)-v x) ≤ v (x+n*d) - v x := by
  let f := fun k : ℕ => v (x+k*d)
  have mid (k : ℕ) (u : k+2 ≤ n) :
      2 * f (k+1) ≤ f k + f (k+2) := by
    have a := h k (by omega)
    have b := h (k+2) u
    have w : x+((k+2:ℕ):ℤ)*d = x+k*d+d+d := by push_cast; ring
    rw [w] at b
    unfold f
    rw [w,show x+((k+1:ℕ):ℤ)*d=x+k*d+d by push_cast; ring]
    exact p.convex _ _ a.1 a.2 b.1 b.2
  have low (k : ℕ) (u : k+1 ≤ n) : f 1-f 0 ≤ f (k+1)-f k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have t := mid k u
      exact (ih (by omega)).trans (by linarith only [t])
  have total (k : ℕ) (u : k ≤ n) : k*(f 1-f 0) ≤ f k - f 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add (ih (by omega)) (low k u)).trans_eq (by ring)
  simpa [f] using total n le_rfl

lemma step_between (n k : ℕ) (p : k ≤ n)
    (a : 0 ≤ x ∧ x < S) (b : 0 ≤ x+n*d ∧ x+n*d < S) : 0 ≤ x+k*d ∧ x+k*d < S := by
  have h : (k:ℤ) ≤ n := by exact_mod_cast p
  by_cases q : 0 ≤ d
  · have w := mul_le_mul_of_nonneg_right h q
    have z : 0 ≤ (k:ℤ)*d := by positivity
    omega
  have w := mul_le_mul_of_nonpos_right h (le_of_not_ge q)
  have z : (k:ℤ)*d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge q)
  omega

#print axioms Cool.segment
#print axioms step_between
end YMCS.Torus.WilsonLoop.Profile
