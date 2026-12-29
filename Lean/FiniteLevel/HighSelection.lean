import HighSuppression
/-!
# Extract an exponential penalty on every specified expensive high link
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open Decimation
open Vacuum (defect)

open Vacuum.Slice (factor normal normal_pos cont_factor)



variable {s r C : ℝ}

def cool (S : Finset (Edge N)) (s : ℝ) (e : Edge N) :=
  if e ∈ S then s/2 else s

def Costly (S : Finset (Edge N)) (r : ℝ) (V : High N) : Prop :=
  ∀ e ∈ S, r ≤ defect (V e)

lemma card_prod (S : Finset (Edge N)) (d : ℝ) :
    ∏ e : Edge N, (if e ∈ S then d else 1) = d ^ S.card := by
  rw [← prod_filter]
  simp

lemma factor_down {g : SU} (p : 0 ≤ s) (e : r ≤ defect g) :
    Vacuum.Slice.factor s g ≤ Vacuum.Slice.factor (s/2) g * exp (-(s/2*r)) := by
  unfold Vacuum.Slice.factor
  rw [← Real.exp_add,Real.exp_le_exp]
  nlinarith

lemma penalty_cost {S : Finset (Edge N)} {V : High N} (p : 0 ≤ s) (t : Costly S r V) :
    penalty V s ≤ factors (cool S s) V * exp (-(s/2*r)) ^ S.card := by
  have e := congrFun (penalty_eq (N:=N) s) V
  rw [e,← card_prod,factors,factors,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => (exp_pos _).le) ?_
  intro i _
  by_cases b : i ∈ S
  · rw [cool,if_pos b,if_pos b]
    exact factor_down p (t i b)
  · rw [cool,if_neg b,if_neg b,mul_one]

lemma cool_value (S : Finset (Edge N)) (a : normal (s/2) / normal s ≤ C) :
    (∫ V, factors (cool S s) V ∂law N) ≤ normalization N s * C^S.card := by
  rw [factors_eval,normalization,← card_prod S,← card_univ,← prod_const,← prod_mul_distrib]
  refine prod_le_prod (fun _ _ => (normal_pos _).le) ?_
  intro i _
  by_cases b : i ∈ S
  · rw [cool,if_pos b,if_pos b,mul_comm]
    exact (div_le_iff₀ (normal_pos s)).mp a
  · rw [cool,if_neg b,if_neg b,mul_one]

end LocalDet

#print axioms LocalDet.card_prod
#print axioms LocalDet.factor_down
#print axioms LocalDet.penalty_cost
#print axioms LocalDet.cool_value

end FiveBox
end YMCS.Marked.FiniteLevel
