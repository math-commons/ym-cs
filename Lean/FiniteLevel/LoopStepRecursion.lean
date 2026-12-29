import LoopStepMutual
/-!
# Dyadic increment control gives a single logarithm plus geometric endpoint errors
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

namespace Band
open Real
def envelope (P Q : ℝ) (j : ℕ) := P + Q * (√2)^j

lemma envelope_mono {P Q : ℝ} (q : 0 ≤ Q) : Monotone (envelope P Q) := by
  intro a b h
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith only [Fan.two_root] : (1:ℝ) ≤ √2) h) q)

variable {j : ℕ} {P Q : ℝ} {v d : ℕ → ℝ}
structure Recursion (P Q : ℝ) (v : ℕ → ℝ) (j : ℕ) : Prop where
  nn : 0 ≤ Q
  initial : v 0 ≤ 2 * envelope P Q 0
  step : ∀ r < j, v (r+1) ≤ max (v r) (v r/2+envelope P Q (r+1))

lemma Recursion.hold (u : Recursion P Q v j) (n : ℕ) (p : n ≤ j) :
    v n ≤ 2 * envelope P Q n := by
  induction n with
  | zero => exact u.initial
  | succ n ih =>
    have a := ih (by omega)
    have b := envelope_mono (P:=P) u.nn (show n ≤ n+1 by omega)
    exact (u.step n p).trans <| max_le (by linarith only [a,b]) (by linarith only [a,b])

theorem Recursion.sum (u : Recursion P Q v j) (s : d 0 ≤ v 0)
    (r : ∀ n < j, d (n+1)-d n ≤ v (n+1)) :
    d j ≤ 2*P*((j:ℝ)+1) + 8*Q*(√2)^j := by
  have z (n : ℕ) (p : n ≤ j) : d n ≤ ∑ m ∈ range (n+1), v m := by
    induction n with
    | zero => simpa using s
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith only [r n p,ih (by omega)]
  calc
    _ ≤ ∑ m ∈ range (j+1), 2*(P + Q * (√2)^m) :=
      (z _ le_rfl).trans (Finset.sum_le_sum (fun m a => u.hold m
        (Nat.le_of_lt_succ (mem_range.mp a))))
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
        Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      linarith only [mul_le_mul_of_nonneg_left (Fan.geo_total j) u.nn]

end Band

end Step

#print axioms Step.Band.envelope_mono
#print axioms Step.Band.Recursion.hold
#print axioms Step.Band.Recursion.sum

end YMCS.Torus.WilsonLoop.Time
