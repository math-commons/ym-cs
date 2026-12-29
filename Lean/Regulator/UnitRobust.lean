import UnitObtain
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

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

variable {α β δ ζ : ℂ} {S h : ℝ}

variable {W : Shape → ℂ} {i : LawIndex} {j₀ : ℕ}

variable {cen : ℝ → ℕ → LawIndex → ℂ}
open Torus.ObservationGrid (SurfaceBound)
open Torus.Bridge.Chart (area)
open YMCS.Torus.ShortTrace
variable {R : ℝ}
variable {Q₀ : Shape → ℂ} {f₀ : Shape → ℝ}

variable {δ₁ B₀ : ℝ}

variable {j₁ L : ℝ}
variable {Qhist : ℝ → ℕ → Shape → ℂ}
def Robust (p : Setup l τ k) (γ D R L d : ℝ) :=
  ∃ (E : ℝ → Table → Table) (η : ℝ), 0 < η ∧
    ∀ᶠ F in atTop, ∀ n W, Accepts p γ D R d F n W →
      ∀ M, confined R L F M → ∀ J, ReadAt p γ D M F n J →
        Adjacent (exp (-(η*F))) (removed l k F n J * reconstructed R F E W M) 1

lemma Accepts.slower {d₁ : ℝ} (e : Accepts p γ D R d F n W) (b : d₁ ≤ d) (g : 0 < F) :
    Accepts p γ D R d₁ F n W := by
  intro M v
  obtain ⟨J,q,x⟩ := e M v
  exact ⟨J,q,x.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right b g.le))) (by norm_num))⟩

theorem Measurements.recover (e : Measurements p γ D R d Qhist) (a : 0 < R) (g : 0 < d)
    (q : CommonScalar p γ D σ T₀ cen) (u : 0 < σ) (s : SurfaceBound k)
    (v : 0 < L) (c : 0 < j₁) : Robust p γ D R L j₁ := by
  obtain ⟨j,t,y⟩ := readiness a (lt_min g c) q u
  have z : ReadingRange l k Qhist R j cen := by
    filter_upwards [e,y,eventually_gt_atTop (0:ℝ)] with F w r f
    exact ⟨r.1,fun n => ⟨(r.2 n).1,(r.2 n).2 _ ((w n).slower (min_le_left _ _) f)⟩⟩
  obtain ⟨E,η,b,h⟩ := z.reconstruct q a t s v u
  refine ⟨E,η,b,?_⟩
  filter_upwards [h,y,eventually_gt_atTop (0:ℝ)] with F m r f n W i
  exact m n W ((r.2 n).2 W (i.slower (min_le_right _ _) f))

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
