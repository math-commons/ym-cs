import PhysicalMatrixDisk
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

open ScoreRows.Propagation.Assembly.Moving (SeriesMat geo)
variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}
    {α m H : ℝ} {s : Layer t}
open ScoreRows.Propagation.Assembly.Moving
variable {Z : SeriesMat l M} {T₀ : Op l M} {Λ θ L D₀ : ℝ}

def matrixFee (l : ℕ+) (r y K : ℝ) := shellFee l (r/4) (physicalSize y*K)

structure MatrixAllowance (l : ℕ+) (r m H : ℝ) (s : Layer t) where
  y : ℝ
  recipe : MixedRecipe s.b y
  fit : FitsHessian l r m s y
  α : ℝ
  L : ℝ
  θ : ℝ
  ha : 0 < α
  le : α ≤ r/4
  lp : 0 < L
  tn : 0 ≤ θ
  hi : θ < 1
  powers : PowersAt l (m/2) (H+m/2) (r/4) (rowFee l r y s.cost) ha.le L θ
  cap : ℝ
  pos : 0 < cap
  small : cap ≤ 1
  room : ∀ d, 0 < d → d ≤ cap → roomFor (H+m/2) L (matrixFee l r y s.cost) θ d
  inside : InsideDisk s.next (halfWidth s*cap)

theorem allow (g : 0 < r) (p : 0 < t) (hm : 0 < m) (hh : 0 < H)
    (c : Admitted l r m s) :
    Nonempty (MatrixAllowance l r m H s) := by
  obtain ⟨y,⟨R⟩,fit⟩ := c
  have e : 0 < r/4 := by positivity
  have n : 0 ≤ rowFee l r y s.cost :=
    mul_nonneg (by norm_num) (shell_nn l e (mul_nonneg (ps_pos R.step).le s.charge))
  obtain ⟨α,L,θ,ha,le,lp,tn,hi,u⟩ := powers_at l e (half_pos hm) (add_pos hh (half_pos hm))
    (le_add_of_nonneg_left hh.le) n
  obtain ⟨d₀,p₀,f,v⟩ := choose_room (H+m/2) L (matrixFee l r y s.cost) hi
  obtain ⟨d,pd,ed,x⟩ := disk_shrink s.next (width_pos s p) p₀
  exact ⟨⟨y,R,fit,α,L,θ,ha,le,lp,tn,hi,u,d,pd,ed.trans f,fun d h a => v d h (a.trans ed),x⟩⟩

namespace MatrixAllowance
variable (w : MatrixAllowance l r m H s)
def ratio := (w.θ+1)/2
def rootFee := (Real.sqrt (H+m/2))⁻¹ * diskCost w.L w.ratio
def logFee := diskCost w.L w.ratio * w.ratio
lemma ratio_pos : 0 < w.ratio := half_pos (add_pos_of_nonneg_of_pos w.tn one_pos)
lemma ratio_lt : w.ratio < 1 := by unfold ratio; linarith [w.hi]
lemma root_positive (hm : 0 < m) (hh : 0 < H) : 0 < w.rootFee := by
  unfold rootFee diskCost
  have f := sub_pos.mpr w.ratio_lt
  have j := w.lp
  positivity

lemma contained (p : 0 < t) (pd : 0 < d) (le : d ≤ w.cap) :
    InsideDisk s.next (halfWidth s*d) :=
  inside_down w.inside (mul_pos (width_pos s p) pd)
    (mul_le_mul_of_nonneg_left le (width_pos s p).le)
end MatrixAllowance

end
end YMCS.Torus.Vacuum.Slice.Continuation
