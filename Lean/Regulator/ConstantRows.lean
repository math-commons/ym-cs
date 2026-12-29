import FrameCost
import WilsonEvaluation

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {p₀ q₀ : ℝ}

variable (T : Op l M)
def unitMat : SeriesMat l M := SpectralRows.embed _ (mat T)

lemma read_unit (v : Value (AngleSlot M →₀ ℕ)) :
    Jacobian.read v (unitMat T) = mat T := by
  ext i j : 2
  simp only [Jacobian.read,unitMat,Matrix.map_apply,SpectralRows.embed,
    SpectralRows.constEntry,WilsonFree.eval_atom]

lemma slow (a : Moment (anchor l M) T α D) (b : r ≤ α) : Moment (anchor l M) T r D := by
  intro i x u c
  have p := (norm_nonneg _).trans (c i)
  simp at p
  exact a i x u fun j => (c j).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right b dist_nonneg)) p)

open Real in
lemma signed (a : Moment (anchor l M) T r D) (c : Axis) :
    (∑ j, exp (r * dist (loc i) (loc (j,c))) * ‖mat T i (j,c)‖) ≤ D := by
  let b := fun j => T (pulse j c) i.1 i.2
  let v := fun j : Free l M => exp (r * dist (loc i) (anchor l M j))
  let t := fun j => if 0 ≤ b j then v j else -v j
  let X : Space2 l M := WithLp.toLp 2 fun j => t j • unitAxis c
  have z (j) : ‖X j‖ ≤ exp (r * dist (anchor l M i.1) (anchor l M j)) * 1 := by
    change ‖t j • unitAxis c‖ ≤ _
    rw [norm_smul,axis_norm]
    simp only [t]
    split <;> simp [v,loc,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  have g := (PiLp.norm_apply_le _ i.2).trans (a i.1 X 1 z)
  rw [mul_one,Real.norm_eq_abs,apply_op i T X,Fintype.sum_prod_type] at g
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans g)
  refine sum_congr rfl (fun j _ => ?_)
  rw [sum_eq_single c]
  · rw [mat,Matrix.of_apply,Complex.norm_real,Real.norm_eq_abs]
    change v j * |b j| = b j * (t j • unitAxis c) c
    rw [PiLp.smul_apply,smul_eq_mul,unitAxis,PiLp.single_eq_same,mul_one,mul_comm (b j)]
    unfold t
    split
    · rename_i e; rw [abs_of_nonneg e]
    rename_i e
    rw [abs_of_neg (lt_of_not_ge e),neg_mul,mul_neg]
  · intro k _ e
    change _ * (t j • unitAxis c) k = _
    simp [unitAxis,e]
  simp

lemma vacuum_price (a : Moment (anchor l M) T r D) :
    KernelRows.Rows (geo l M hr) (unitMat T) (3*D) := by
  apply SpectralRows.initial
  intro i
  rw [Fintype.sum_prod_type,sum_comm]
  exact (sum_le_sum fun c _ => signed i T a c).trans_eq (by simp [Axis])

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
