import LoopStability
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
/-!
# The root mean square invariant distance on random SU(2) holonomies
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Average
open LatticePaths Vacuum Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap
variable {N : Shape} {d : ℕ} {β : ℝ} {l : ℕ}


variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]

def mat (a : C(X,SU)) (x : X) := (a x).val

lemma finite (a : C(X,SU)) : MemLp (mat a) 2 μ :=
  (continuous_subtype_val.comp a.continuous).memLp_of_hasCompactSupport (.of_compactSpace _)

def rms (a b : C(X,SU)) := lpNorm (mat a - mat b) 2 μ

lemma distance_eq (a b : C(X,SU)) :
    rms μ a b = Real.sqrt (∫ x, (op.d (a x) (b x))^2 ∂μ) := by
  rw [rms,lpNorm_eq_integral_norm_rpow_toReal (by norm_num)
    (by norm_num) ((finite μ a).sub (finite μ b)).1,Real.sqrt_eq_rpow]
  norm_num [op,mat]

def metric : InvariantDistance C(X,SU) where
  d := rms μ
  zero a := by simp [rms]
  triangle a b c := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (finite μ a) (finite μ b) (by norm_num)
  left a b c := by
    rw [distance_eq,distance_eq]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    exact congrArg (· ^ 2) (op.left (a x) (b x) (c x))
  right a b c := by
    rw [distance_eq,distance_eq]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    exact congrArg (· ^ 2) (op.right (a x) (b x) (c x))

lemma square (a b : C(X,SU)) :
    ((metric μ).d a b)^2 = ∫ x, (op.d (a x) (b x))^2 ∂μ := by
  change (rms μ a b)^2 = _
  rw [distance_eq,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

lemma swap (a b : C(X,SU)) : (metric μ).d a b = (metric μ).d b a :=
  lpNorm_sub_comm _ _ _ _

#print axioms finite
#print axioms distance_eq
#print axioms square
#print axioms swap

end YMCS.Torus.WilsonLoop.Average
