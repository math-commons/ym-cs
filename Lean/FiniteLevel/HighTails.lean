import HighSelection
/-!
# A uniform cost per selected high link in the original signed integrand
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



def restrictedWeight (β : ℝ) (k : ℤ) (Q : Field N) (S : Finset (Edge N)) (r : ℝ) :=
  ∫ V in {V | Costly S r V}, ‖density β k (expand Q V)‖ ∂law N

lemma costly_meas (S : Finset (Edge N)) (r : ℝ) :
    MeasurableSet {V | Costly S r V} := by
  have eq : {V | Costly S r V} = ⋂ e ∈ S, {V : High N | r ≤ defect (V e)} := by
    ext V
    simp [Costly]
  rw [eq]
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ =>
    (isClosed_le continuous_const (Vacuum.defect_continuous.comp (continuous_apply e))).measurableSet

lemma restricted (Q : Field N) (S : Finset (Edge N)) (r : ℝ) {m β s C : ℝ} {k : ℤ}
    (h : ∀ a, m ≤ (((Decimation.twice N) a).val:ℝ))
    (p : 0 ≤ s) (v : 3*s ≤ margin β k) (c : normal (s/2) / normal s ≤ C) :
    restrictedWeight β k Q S r ≤ allowance Q k m s * normalization N s *
      (C * exp (-(s/2*r))) ^ S.card := by
  let A := allowance Q k m s
  let d := exp (-(s/2*r)) ^ S.card
  have t := allowance_nn Q k m s
  have f : Integrable (fun V => A * (factors (cool S s) V * d)) (law N) :=
    ((factors_int _).mul_const d).const_mul A
  unfold restrictedWeight
  refine le_trans ?_ ((setIntegral_le_integral (s:={V | Costly S r V}) f
    (ae_of_all _ fun V => mul_nonneg t (mul_nonneg (factors_nn _ V)
      (show 0 ≤ d by unfold d; positivity)))).trans ?_)
  · refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      f.integrableOn (ae_restrict_of_forall_mem (costly_meas S r) ?_)
    exact fun V e => (joint Q V h p v).trans (mul_le_mul_of_nonneg_left (penalty_cost p e) t)
  · rw [integral_const_mul,integral_mul_const,mul_pow,mul_assoc (allowance _ _ _ _),
      ← mul_assoc (normalization _ _)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (cool_value S c) (by unfold d; positivity)) t

theorem high_tail : ∃ C : ℝ, 0 < C ∧ ∀ {M : Shape} (Q : Field M)
    (S : Finset (Edge M)) (r : ℝ) {m β s : ℝ} {k : ℤ},
    (∀ a, m ≤ (((Decimation.twice M) a).val:ℝ)) →
    1 ≤ s → 3*s ≤ margin β k →
    restrictedWeight β k Q S r ≤ allowance Q k m s * normalization M s *
      (C * exp (-(s/2*r))) ^ S.card := by
  obtain ⟨C,c,a⟩ := Vacuum.Forest.uniform_noise
  refine ⟨C,c,?_⟩
  intro M Q S r m β s k h p v
  exact restricted Q S r h (zero_le_one.trans p) v (a _ p)

end LocalDet

#print axioms LocalDet.costly_meas
#print axioms LocalDet.restricted
#print axioms LocalDet.high_tail

end FiveBox
end YMCS.Marked.FiniteLevel
