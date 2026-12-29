import DepthLaw
import LiftFixed

/-! The arbitrary log branch and the identical stopping determinant
both drop out on the entire real cap at a fixed coupling. -/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open Smoothing.MatrixData RootGauge YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ} {J J' : Laws M} {X X' : CoreRows M}

def centered (p : Setup l τ k) (F : ℝ) (X : CoreRows M) (u : AngleBox M p.c) :=
  X.atAngle p.t F u.val - X.atAngle p.t F 0

lemma centered_cont (g : Gate p.t) (F : ℝ) (X : CoreRows M) :
    Continuous (centered p F X) := by
  let f : AngleBox M p.c → AngleBox M p.c :=
    fun u => ⟨enter p.t u.val,(g.inside (u.property.trans (smaller p).le)).trans u.property⟩
  have s : Continuous f := by
    apply Continuous.subtype_mk
    exact continuous_iff_continuousAt.mpr fun u =>
      (g.regular (u.property.trans_lt (smaller p))).continuousAt.comp
        continuous_subtype_val.continuousAt
  have a := Complex.continuous_re.comp ((cube_series p X.classical).comp s)
  have h := (a.mul (continuous_const (y := p.t^2))).mul (continuous_const (y := F))
  exact (((Complex.continuous_ofReal.comp h).neg).add (cube_series p X.quantum)).sub
    (continuous_const (y := X.atAngle p.t F 0))

lemma ratio_at (r : DescribesAt p D F J X) (s : Anchor p J (anchoredLog p J))
    (u : AngleBox M p.c) :
    Complex.exp (anchoredLog p J u) = Complex.exp (centered p F X u) *
      (determinant k (expPoint p.t u.val)/determinant k (1 : Field M)) := by
  simpa only [centered,s.2.2.2 u,mul_div_cancel_left₀ _ s.2.2.1] using r.ratio u.property

theorem same_determinant (g : Gate p.t)
    (r : DescribesAt p D F J X) (s : Anchor p J (anchoredLog p J))
    (r' : DescribesAt p D F J' X') (s' : Anchor p J' (anchoredLog p J')) :
    ∀ u : AngleBox M p.c, anchoredLog p J' u - anchoredLog p J u =
      centered p F X' u - centered p F X u := by
  apply congrFun
  refine forced (p := p) (s'.1.sub s.1) ((centered_cont g F X').sub
    (centered_cont g F X)) ?_ ?_
  · rw [s.2.1,s'.2.1]
    simp only [centered,origin,sub_self]
  intro u
  rw [Complex.exp_sub,Complex.exp_sub,div_eq_div_iff (Complex.exp_ne_zero _) (Complex.exp_ne_zero _),
    ratio_at r' s',ratio_at r s]
  ring

lemma Produced.D1 {n' : ℕ} (g : Gate p.t)
    (w : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    (h : Produced p γ D P H₀ n M F J X) (a : 0 < n)
    (h' : Produced p γ D P H₀ n' M F J' X') (a' : 0 < n') (u : AngleBox M p.c) :
    (Forest.count M : ℂ) * (perLog p J' u - perLog p J u) =
      centered p F X' u - centered p F X u := by
  have c : (Forest.count M : ℂ) ≠ 0 := by exact_mod_cast (Forest.count_pos M).ne'
  rw [perLog,perLog,mul_sub,mul_div_cancel₀ _ c,mul_div_cancel₀ _ c]
  exact same_determinant g (h.rows g a) (h.read.anchored w)
    (h'.rows g a') (h'.read.anchored w) u

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
