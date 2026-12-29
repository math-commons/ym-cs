import RefPositive
import RefFloor
import RefPair
/-!
# Uniform propagation of a logarithmic rectangle bound
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

variable {f : ℕ → ℝ} {m n : ℕ}

/-- Secants from the origin increase for a convex sequence. -/
lemma next_rate (z : f 0 = 0)
    (h : ∀ i : ℕ, i+2 ≤ n → 2*f (i+1) ≤ f i + f (i+2))
    (d : m+1 ≤ n) : (m+1:ℝ) * f m ≤ m * f (m+1) := by
  induction m with
  | zero => simp [z]
  | succ i ih =>
    have k := mul_le_mul_of_nonneg_left (h i d)
      (show 0 ≤ (i:ℝ)+1 by positivity)
    rw [Nat.cast_succ]
    linarith only [ih (by omega),k]

theorem secant (z : f 0 = 0)
    (h : ∀ i : ℕ, i+2 ≤ n → 2*f (i+1) ≤ f i + f (i+2))
    (a : 0 < m) (b : m ≤ n) : (n:ℝ)*f m ≤ m*f n := by
  have g : ∀ j, m ≤ j → j ≤ n → f m / m ≤ f j / j := by
    intro j q
    induction j, q using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ i p ih =>
      intro u
      refine (ih (by omega)).trans ?_
      have e : 0 < (i:ℝ) := by exact_mod_cast a.trans_le p
      rw [div_le_div_iff₀ e (by positivity),Nat.cast_succ,mul_comm,mul_comm (f _)]
      exact next_rate z h u
  have y := (div_le_div_iff₀ (by positivity : 0 < (m:ℝ))
    (show 0 < (n:ℝ) by exact_mod_cast a.trans_le b)).mp (g n b le_rfl)
  rwa [mul_comm,mul_comm (m:ℝ)]

end Step

#print axioms Step.next_rate
#print axioms Step.secant

end YMCS.Torus.WilsonLoop.Time
