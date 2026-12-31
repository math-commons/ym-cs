import JetInputs
/-!
# Subtracting the change of normalization in the first correction

Every integral on the right is against the conditioned Gaussian product.
The leading fields, the cubic and quartic insertions, and the two pieces
of the unmarked exponent belong to the same chart.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    {n : ℕ} (tag : α → Option (Fin n)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin n ↪ ι) (hit : Support V j tag)

def vacuumTwo := ∫ X, termTwo V P tag v s X ∂gaussian ι P

def base (i : Fin n) := ∫ X, quadField V P tag v s i X ∂gaussian ι P

def meanResponse (i : Fin n) :=
  (∫ X, firstTwo V P tag v s i X ∂gaussian ι P) - vacuumTwo V P tag v s * base V P tag v s i

def pairResponse (i k : Fin n) :=
  (∫ X, bothTwo V P tag v s i k X ∂gaussian ι P) - vacuumTwo V P tag v s *
    (∫ X, quadField V P tag v s i X * quadField V P tag v s k X ∂gaussian ι P) -
    base V P tag v s i * meanResponse V P tag v s k -
    meanResponse V P tag v s i * base V P tag v s k

include row hv

lemma sample_Z_zero : sample (grade V tag) (character v hv) 0 (Z V P tag s) = 1 := by
  letI := gaussian_prob ι P
  rw [Z,← ContinuousLinearMap.integral_comp_comm _ (weight_int V P tag s row)]
  have z (X) : sample (grade V tag) (character v hv) 0 (weight V P tag s X) = 1 :=
    (weight_sample V P tag v s row hv X).1
  simp [z]

lemma sample_Z_two : sample (grade V tag) (character v hv) 2 (Z V P tag s) =
    vacuumTwo V P tag v s := by
  rw [Z,← ContinuousLinearMap.integral_comp_comm _ (weight_int V P tag s row)]
  apply integral_congr_ae
  exact Eventually.of_forall fun X => (weight_sample V P tag v s row hv X).2.2

include hit
lemma sample_base (q : Quiet V tag v) (i : Fin n) :
    sample (grade V tag) (character v hv) 0 (single V P tag s j i) = base V P tag v s i := by
  rw [mean_sample V P tag v s row hv j hit q]
  exact gaussian_mean V P j tag v s row hv hit q i

theorem sample_response (q : Quiet V tag v) (i : Fin n) :
    sample (grade V tag) (character v hv) 2 (single V P tag s j i) =
      meanResponse V P tag v s i := by
  have h := congrArg (sample (grade V tag) (character v hv) 2) (first_eq V P tag s row j hit i)
  rw [mul2 _ _ (grade_add V tag),sample_Z_zero V P tag v s row hv,
    sample_Z_two V P tag v s row hv,mean_odd V P tag v s row hv j hit q,
    sample_base V P tag v s row hv j hit q,one_mul,mul_zero,add_zero,first,
    ← ContinuousLinearMap.integral_comp_comm _ (first_int V P tag s row i)] at h
  simp_rw [first_sample V P tag v s row hv q] at h
  exact eq_sub_of_add_eq h.symm

theorem inherited_four (q : Quiet V tag v) (i : Fin n) :
    shell (highOrder V) (LocalTag.series V (twice P s) j tag volume i v) 4 =
      meanResponse V P tag v s i := by
  rw [← sample_response V P tag v s row hv j hit q]
  exact (mean_sample V P tag v s row hv j hit q i 2).symm

#print axioms inherited_four
end YMCS.Curvature.Jet.Response
end
