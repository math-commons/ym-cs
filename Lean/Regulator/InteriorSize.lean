import MovingBounds
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

variable {E : Branch l M β τ A} {V : Field M}

def factor (b y : ℝ) := 16 * y⁻¹ * b

theorem code_bound (e : 0 < y) (s : 0 < σ) (f : 0 < b) (p : 0 < t) (a : t ≤ 1/2)
    (c : LocalChoice B E q d hr σ (b/4) t X) (v : Small q V) :
    ‖codeAt y (basePoint E V)‖ ≤ factor b y * σ := by
  have z : 0 < σ*(b/4) := by positivity
  have h := c.valid _ v
  have u : σ*(b/4)/2 ≤ σ*b := by nlinarith
  have k : ‖place l M (basePoint E V,0)‖ ≤ σ*b := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
    rintro (j|j|j)
    · change ‖(0:ℝ)‖ ≤ _
      rw [norm_zero]; positivity
    · change |rawCoord _ _ (E.center V) j.1 j.2| ≤ _
      rw [c.center V v,choose,raw_coords]
      exact (bounded c.series z p h j.1 j.2).trans u
    · change ‖Vacuum.coord V j.1 j.2‖ ≤ _
      exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans
        (h.le.trans ((mul_le_mul_of_nonneg_left a z.le).trans
          (by rw [← div_eq_mul_one_div]; exact u))))
  rw [code_scale,encode,_root_.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr e)]
  unfold factor
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k (by positivity))
    (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring)

lemma shell_nn (l : ℕ+) (g : 0 < r) (k : 0 ≤ K) : 0 ≤ shellFee l r K :=
  mul_nonneg (mul_nonneg (by norm_num) (shell_pos l g).le) k

def drift (l : ℕ+) (r y K : ℝ) := shellFee l (r/2) (physicalSize y*K)
def rowFee (l : ℕ+) (r y K : ℝ) := 3 * shellFee l (r/4) (physicalSize y*K)

def FitsHessian (l : ℕ+) (r m : ℝ) (s : Layer t) (y : ℝ) :=
  factor s.b y * s.σ < 1/2 ∧ drift l r y s.cost * (factor s.b y * s.σ) ≤ m/2

end
end YMCS.Torus.Vacuum.Slice.Continuation
