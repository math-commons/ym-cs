import LoopTimeUnitChannel
/-!
# Wilson trial vectors as physical time averages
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Transfer
variable (A : CommonTime.Flow E)

open CommonTime
variable [CompleteSpace E] (x : E) (n : ℕ)

def trajectory (t : ℝ) :=
  (reduced A).T n ((reduced A).T t.toNNReal (delta (reduced A) (project A x)))

lemma trajectory_norm (t : ℝ) :
    ‖trajectory A x n t‖ ≤ ‖delta (reduced A) (project A x)‖ :=
  ((reduced A).contract _ _).trans ((reduced A).contract _ _)

lemma trajectory_cont : Continuous (trajectory A x n) :=
  ((reduced A).T n).continuous.comp ((strong A _).comp (by fun_prop : Continuous Real.toNNReal))

lemma trajectory_int : Integrable (trajectory A x n) slit :=
  (integrable_const _).mono' (trajectory_cont A x n).aestronglyMeasurable
    (Eventually.of_forall (trajectory_norm A x n))

lemma unit_mean : average A 1 x = ∫ t, traceOrbit A x t ∂slit := by
  rw [average,primitive,NNReal.coe_one,inv_one,one_smul,intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  rfl

lemma trajectory_integral :
    (reduced A).T n (trial A x) = ∫ t, trajectory A x n t ∂slit := by
  let V := reduced A
  let K := (V.T n).comp (diff V 1)
  have i : Integrable (traceOrbit A x) slit :=
    (integrableOn_Icc_iff_integrableOn_Ioo).mp ((orbit_regularity A x).integrableOn_Icc)
  have e : trajectory A x n = fun t => K (traceOrbit A x t) := by
    funext t
    unfold K
    rw [ContinuousLinearMap.comp_apply,diff_one,traceOrbit,commute]
    rfl
  rw [trial,unit_mean,e,K.integral_comp_comm i]
  simp only [K,ContinuousLinearMap.comp_apply,diff_one]
  rfl

lemma trajectory_inner_int :
    Integrable (fun z : ℝ × ℝ => ⟪trajectory A x n z.1,trajectory A x n z.2⟫_ℂ)
      (slit.prod slit) := by
  have c := trajectory_cont A x n
  let b := ‖delta (reduced A) (project A x)‖
  refine (integrable_const (b*b)).mono' ((c.comp continuous_fst).inner
    (c.comp continuous_snd)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun z => (norm_inner_le_norm (𝕜:=ℂ) _ _).trans
    (mul_le_mul (trajectory_norm A x n z.1) (trajectory_norm A x n z.2)
      (norm_nonneg _) (norm_nonneg _))

lemma trial_pair (y : support A) :
    ⟪(reduced A).T n (trial A x),y⟫_ℂ =
      ∫ t, ⟪trajectory A x n t,y⟫_ℂ ∂slit := by
  rw [trajectory_integral,← inner_conj_symm,← integral_inner (trajectory_int A x n),
    ← integral_conj]
  simp only [inner_conj_symm]

lemma trial_self :
    (‖(reduced A).T n (trial A x)‖^2) =
      (∫ z : ℝ × ℝ, ⟪trajectory A x n z.1,trajectory A x n z.2⟫_ℂ ∂slit.prod slit).re := by
  rw [integral_prod _ (trajectory_inner_int A x n)]
  simp_rw [integral_inner (trajectory_int A x n)]
  rw [← trajectory_integral,← trial_pair]
  exact (inner_self_eq_norm_sq (𝕜:=ℂ) _).symm

end Transfer

#print axioms Transfer.trajectory_norm
#print axioms Transfer.trajectory_cont
#print axioms Transfer.trajectory_int
#print axioms Transfer.unit_mean
#print axioms Transfer.trajectory_integral
#print axioms Transfer.trajectory_inner_int
#print axioms Transfer.trial_pair
#print axioms Transfer.trial_self

end YMCS.Torus.WilsonLoop.Time
