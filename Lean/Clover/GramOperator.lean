import GramColumns
/-!
# A row estimate for the change in the normalized Wilson Gram matrix
-/
set_option autoImplicit false
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Gram
noncomputable section
variable {N : Shape}
open YMCS.Ward.Path YMCS.RootCount YMCS.AbsoluteSeries YMCS.KernelRows
open YMCS.SpectralRows YMCS.SpatialCost Real
open YMCS.RowSubstitution YMCS.Evaluation YMCS.AbsoluteComposition
open YMCS.MeanSeries
variable {J : Type} {r ρ : ℝ} {p : J → Point N 1} {hr : 0 ≤ r}


def shift (ρ : ℝ) (T : Input N J) := (1/5:ℝ) • perturb ρ T
def change (ρ : ℝ) (T : Input N J) :=
  - (embed _ (free N)ᴴ * shift ρ T + adj (shift ρ T) * (embed _ (free N) + shift ρ T))
def residual (ρ : ℝ) (T : Input N J) :=
  embed _ (1 - (free N)ᴴ * free N) + change ρ T

def fee (r ρ : ℝ) : ℝ :=
  budget * initial r ρ + initial r ρ * (budget + initial r ρ)

lemma positive (hp : 0 ≤ ρ) : 0 ≤ fee r ρ := by
  have := initial_pos hp r
  have := budget_pos
  unfold fee
  positivity

lemma free_row (hr : 0 ≤ r) (sm : r ≤ 1) (a : State N) :
    ∑ b, exp (r * dist (site a) (site b)) * ‖free N a b‖ ≤ budget := by
  refine (row (free_range N) (bounded N) hr a).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
    (price_pos (by norm_num : (0:ℝ)<1)).le

theorem cost_change {T : Input N J} (sm : r ≤ 1) (hp : 0 ≤ ρ) (hs : ρ ≤ 1/4)
    (ht : Fits p hr T 1) :
    Rows (actual site p hr) (change ρ T) (fee r ρ) := by
  have z := initial_pos hp r
  have b := budget_pos
  have h : Rows (actual site p hr) (shift ρ T) (initial r ρ) := by
    refine KernelRows.mono (KernelRows.scale (perturb_row p hr hp hs ht) (1/5)) ?_
    exact mul_le_of_le_one_left z (by norm_num)
  have g : Rows (actual site p hr) (adj (shift ρ T)) (initial r ρ) := by
    intro i
    refine le_trans ?_ (adj_cost hp hs ht i)
    refine sum_le_sum fun j _ => ?_
    simp only [adj,Matrix.map_apply,transpose_apply,reflect_cost,shift,Matrix.smul_apply,scaleCost]
    exact mul_le_of_le_one_left (SpatialCost.nonneg _ _) (by norm_num)
  have f := SpectralRows.initial site p hr (free N) (free_row hr sm)
  have f' := SpectralRows.initial site p hr (free N)ᴴ (adjoint_row hr sm)
  exact KernelInverse.negate (KernelRows.pair (product f' h z)
    (product g (KernelRows.pair f h) (add_nonneg b.le z)))

def scaled (U : Field N) := (1/5:ℝ) • dirac U
def defect (U : Field N) := 1 - (scaled U)ᴴ * scaled U

theorem read_change {T : Input N J} (hp : 0 ≤ ρ) (hs : ρ ≤ 1/4)
    (ht : Fits p hr T 1) {v : Value (J →₀ ℕ)} {u : Vacuum.Space N}
    (hv : RealPoint v) (hu : Reads T v u) :
    ev v (residual ρ T) = defect (chart ρ u) := by
  have read : ev v (shift ρ T) = scaled (chart ρ u) - free N := by
    have h := perturb_read p hr hp hs ht hu
    rw [shift,scaled,free,← smul_sub,← h]
    ext i j
    simp only [ev,Matrix.smul_apply,Matrix.map_apply,map_smul]
  let e : Coeff N J →ₐ[ℝ] Kernel N := (evaluate v).mapMatrix
  have h₁ (A : Kernel N) : e (embed _ A) = A := ev_embed v A
  have h₂ : e (adj (shift ρ T)) = (e (shift ρ T))ᴴ := adj_read _ hv
  change e (shift ρ T) = _ at read
  change e (residual ρ T) = _
  rw [residual,change,map_add,map_neg,map_add,map_mul,map_mul,map_add,h₁,h₁,h₁,
    h₂,read,conjTranspose_sub,add_sub_cancel,defect,mul_sub,sub_mul]
  abel

#print axioms cost_change
#print axioms read_change

end
end YMCS.Torus.WilsonFree.Gram
