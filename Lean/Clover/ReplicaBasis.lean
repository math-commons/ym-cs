import ProbeCriterion
/-!
# One-link features for the two-copy statistic
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}

namespace Probe
variable {S K B : ℝ}

namespace Replica
open scoped ComplexConjugate
variable {V₁ V₂ : Field M} {N : ℕ} {g₁ g₂ : SU}

open Matrix
def soft (g : SU) := 1-defect g/2

lemma trace_entry (g : SU) : soft g = (1+(g.val 0 0).re)/2 := by
  rw [soft,defect, Matrix.trace_fin_two, (quaternion g).1, Complex.add_re,Complex.conj_re]
  ring

lemma q_range (g : SU) : soft g ∈ Set.Icc (0:ℝ) 1 := by
  have h₀ := abs_le.mp ((Complex.abs_re_le_norm _).trans (entry_le g.property 0 0))
  rw [trace_entry]
  constructor <;> linarith

lemma q_one : soft 1 = 1 := by
  rw [trace_entry]
  change (1+((1:Block) 0 0).re)/2 = 1
  norm_num

lemma q_cont : Continuous soft := continuous_const.sub (defect_continuous.div_const _)

def axis (g : SU) (i : Fin 5) : ℝ :=
  ![1,(g.val 0 0).re,(g.val 0 0).im,(g.val 0 1).re,(g.val 0 1).im] i / √2

lemma axis_cont (i : Fin 5) : Continuous fun g => axis g i := by
  have e (j : Color) : Continuous (fun g : SU => g.val 0 j) :=
    continuous_subtype_val.matrix_elem _ _
  fin_cases i <;> simp only [axis] <;>
    first | exact continuous_const.div_const _
          | exact (Complex.continuous_re.comp (e _)).div_const _
          | exact (Complex.continuous_im.comp (e _)).div_const _

lemma expand (x y : SU) : soft (x*y⁻¹) = ∑ i, axis x i * axis y i := by
  rw [trace_entry]
  change (1+((x.val*y.valᴴ) 0 0).re)/2 = _
  simp [Matrix.mul_apply,Fin.sum_univ_succ,axis,Complex.mul_re,Color,Complex.add_re,
    Matrix.conjTranspose_apply,div_mul_div_comm,← sq,Real.sq_sqrt]
  ring

#print axioms expand
#print axioms axis_cont

end Replica

end Probe
end YMCS.Level.PureGuard
