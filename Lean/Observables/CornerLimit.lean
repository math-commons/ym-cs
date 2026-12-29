import CornerRow

/-!
# Remove the auxiliary polynomial cutoff for a continuous complex observable
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Corner
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart
open LengthChange (rect count Port)
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → WilsonSlice.Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

variable {u v w c i : ℕ} {d e : Axis} {f g : Input → ℂ}
open Sewing (Encodes)



variable {D : Gate (model p j h) I} {A : WilsonSlice.Mat I} {q : Interior N r → ℂ}
open YMCS.StripPrice YMCS.StripPrice.Cut
open Real
open Torus.Vacuum Torus.Vacuum.Comparison

def marked (β : ℝ) (l : ℕ) (N : Shape) (f : Input → ℂ) :=
  ∫ U : Field N, density β l U * f (input U) ∂prior N

def value (β : ℝ) (l : ℕ) (N : Shape) (f : Input → ℂ) :=
  ‖expectation β l (fun U : Field N => f (input U))‖

lemma marked_limit (v : 0 ≤ β) (l : ℕ) (N : Shape) (z : Continuous f) :
    Tendsto (fun j => raw β l j N f) atTop (𝓝 (marked β l N f)) := by
  have a := z.comp (input_cont (N:=N))
  unfold raw marked
  apply tendsto_integral_of_dominated_convergence
    (bound := fun U : Field N => ‖(dirac U).det ^ l‖ * ‖f (input U)‖)
  · intro j
    exact (((Complex.continuous_ofReal.comp (polynomial_cont _ _)).mul
      (dirac_continuous.matrix_det.pow l)).mul a).aestronglyMeasurable
  · exact ((dirac_continuous.matrix_det.pow l).norm.mul a.norm).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · intro j
    filter_upwards with U
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [Plane.charge,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (polynomial_pos v j U).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (polynomial_bound v j U)
  filter_upwards with U
  simp only [density,determinant,Int.natAbs_natCast,Plane.charge]
  exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp
    (polynomial_limit β U)).mul_const _).mul_const _

lemma value_eq (v : 0 ≤ β) (l : ℕ) (N : Shape) (f : Input → ℂ) :
    value β l N f = ‖marked β l N f‖ / (Z N β l).re := by
  rw [value,expectation,norm_div,(strict_trace N v l).1,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (strict_trace N v l).2]
  rfl

lemma value_limit (v : 0 ≤ β) (l : ℕ) (N : Shape) (z : Continuous f) :
    Tendsto (fun j => ‖raw β l j N f‖ / Chart.signedSum β l j N) atTop (𝓝 (value β l N f)) := by
  rw [value_eq v]
  simpa only [Int.natAbs_natCast,Pi.div_def] using
    (marked_limit v l N z).norm.div (signed_limit v l N) (strict_trace N v l).2.ne'

#print axioms marked_limit
#print axioms value_eq
#print axioms value_limit

end YMCS.Marked.Corner
