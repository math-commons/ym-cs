import GramTransfer
/-!
# A bound on changes between frames survives stationary transfer
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open ScoreRows ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open Comparison YMCS.SeriesGradient
noncomputable section
variable {l : ℕ+} {M : Shape} {r ρ t J m H d δ τ β K : ℝ}
  {G : Dens M} {w : Ledger} {A Q : Field M → ℝ} {I : Laws M} {k : ℕ}
variable {A₀ : Field (fine l M) → ℝ}
  {B E : Branch l M β τ A₀} {s : Layer t} {g : 0 < r}
  {P : MatrixAllowance l r m H s} (j : Realization g P B E)
  {V : SeriesMat l M} {z : ℝ}
  (u : AngleSlot M → ℝ) (hu : Propagation.Box u)
  (p : 0 < t) (a : t ≤ 1/2) (f : HighFits P d z δ)
  (h : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (O : Op l M) (ev : YMCS.Jacobian.read (unitPoint u hu) V = mat O)
  (pr : 0 < ρ) (room : s.b*δ ≤ ρ)
  {F : Dens (fine l M)}

def centerRows (V : SeriesMat l M) (d z ρ : ℝ) (F : Dens (fine l M)) :=
  centerTransfer (j.carried V d z ρ F)

def bundleCost (l : ℕ+) (b : ℝ) := (l.val:ℝ)^3 * b

variable {b : ℝ} (tr : ReadsRoots E (halfWidth s*d) (m/2) (H+m/2) (j.matrix d) V)
include p a f h tr pr room

theorem Realization.bundle (F : Dens (fine l M)) (u : AngleSlot M → ℝ) (hu : Propagation.Box u) :
    ∃ v : AngleSlot (fine l M) → ℝ, Propagation.Box v ∧
      lift (atField ρ v) = E.center (outputLink s d u) ∧
      ∀ i : Site M, evaluateReal (centerRows j V d z ρ F i) u =
        ∑ y : Site (fine l M) with parent l M y = i, evaluateReal (F y) v := by
  obtain ⟨W,_,_,read⟩ := tr u hu
  exact j.center_parts u hu p a f h _ read pr room F

theorem Realization.center_value (F : Dens (fine l M)) (u : AngleSlot M → ℝ)
    (hu : Propagation.Box u) :
    ∃ v : AngleSlot (fine l M) → ℝ, Propagation.Box v ∧
      lift (atField ρ v) = E.center (outputLink s d u) ∧
      YMCS.SeriesGradient.total (centerRows j V d z ρ F) u = YMCS.SeriesGradient.total F v := by
  obtain ⟨v,hv,eq,b⟩ := j.bundle p a f h pr room tr F u hu
  refine ⟨v,hv,eq,?_⟩
  simp only [YMCS.SeriesGradient.total,b,sum_fiberwise]

theorem Realization.center_frames (hb : 0 ≤ b) (ag : LocalVariation ρ b F) :
    LocalVariation (halfWidth s*d) (bundleCost l b) (centerRows j V d z ρ F) := by
  intro v u hv hu g₀ e i
  obtain ⟨v₁,hv₁,ev,vv⟩ := j.bundle p a f h pr room tr F v hv
  obtain ⟨u₁,hu₁,eu,uu⟩ := j.bundle p a f h pr room tr F u hu
  change outputLink s d v = rotate g₀ (outputLink s d u) at e
  have sm (x : AngleSlot M → ℝ) (hx : Propagation.Box x) :
      Small s.next.q (outputLink s d x) :=
    interior_region (P.contained p f.1 f.2.1 hx)
  have same : lift (atField ρ v₁) = rotate (expand l M g₀) (lift (atField ρ u₁)) := by
    rw [ev,eu,e]
    exact j.center.matched.1 _ g₀ (sm u hu) (e ▸ sm v hv)
  rw [uu,vv,Complex.re_sum,Complex.re_sum]
  refine (sum_le_sum fun y _ => ag v₁ u₁ hv₁ hu₁ _ same y).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,bundleCost]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast YMCS.Ward.Path.cube l i) hb)

#print axioms Realization.center_value
#print axioms Realization.center_frames

end
end YMCS.Torus.Vacuum.Slice.Continuation
