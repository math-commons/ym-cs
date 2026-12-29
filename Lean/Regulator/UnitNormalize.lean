import UnitCompare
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

open Torus.ObservationGrid (bare)
open Torus.Bridge.Chart (extra)

def normalizedCenter (l : ℕ+) (k : ℤ) (F : ℝ) (n : ℕ) (α : ℂ) :=
  α / Complex.exp (originalPrice l k F n : ℂ)

def excess (l : ℕ+) (k : ℤ) (F : ℝ) (n : ℕ) (M : Shape) :=
  Torus.Bridge.Chart.extra (Torus.ObservationGrid.bare k (F*l.val^n)) (inputGrid l n M)

lemma factored (l : ℕ+) (k : ℤ) (f : 0 < F) (n : ℕ) (M : Shape) :
    (source l k M F n).trace = Complex.exp (originalPrice l k F n : ℂ) ^ volumeNat M *
      Complex.exp (excess l k F n M : ℂ) := by
  have v := strict_trace (inputGrid l n M) (by positivity : 0 ≤ F*l.val^n) k
  change Z _ _ _ = _
  conv_lhs => rw [v.1]
  rw [excess,← price_source,← Complex.exp_nat_mul,← Complex.exp_add]
  have e : (volumeNat M:ℂ) = (Forest.count M:ℂ) := by
    rw [← cast_vol,Complex.ofReal_natCast]
  rw [e,Complex.ofReal_sub,Complex.ofReal_mul,add_sub_cancel,← Complex.ofReal_exp,
    rawLog,exp_log v.2]

lemma Across.normal (h : Across p γ D σ T₀ F n .signed α)
    (f : 0 < F) (b : T₀ ≤ T) (v : F ≤ exp (2*σ*T))
    (x : ReadAt p γ D M F n J) (s : SideFloor 1 T M) :
    Adjacent (Forest.count M*exp (-(σ*T))) (removed l k F n J)
      (normalizedCenter l k F n α ^ volumeNat M / Complex.exp (excess l k F n M : ℂ)) := by
  obtain ⟨w,g,q⟩ := h.2 _ b v x s
  change J.a 1 = _ at q
  refine ⟨w,g,?_⟩
  rw [removed,q,factored l k f,normalizedCenter,div_pow]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
