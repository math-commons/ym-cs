import CoreValue
import CoreCeiling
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

variable {ι : Type*} {L : Filter ι} {s : ι → ℝ} {depth : ι → ℕ} {h : ℕ}

def coreRow (p : Setup l τ k) (γ D D' A d : ℝ) (M : Shape) (s : ι → ℝ)
    (depth : ι → ℕ) :=
  fun i => actualCore p γ D D' A d (s i) M (depth i)
def coreAt (p : Setup l τ k) (γ D D' A d : ℝ) (M : Shape) (s : ι → ℝ)
    (depth : ι → ℕ) :=
  fun i => reducedAt p (selected p γ D D' A d (s i) M (depth i))

def Admits (p : Setup l τ k) (γ D D' A V d a σ : ℝ) (M : Shape) (s : ι → ℝ)
    (depth : ι → ℕ) (L : Filter ι) :=
  ∀ᶠ i in L, ValidAt p γ D D' A V d a σ (s i) ∧ WindowSize a V (s i) M ∧ 0 < depth i

lemma Admits.pointwise [L.NeBot] (ad : Admits p γ D D' A V d a σ M s depth L)
    (f : Tendsto s L (𝓝 B)) (t : CoreTest (coreRow p γ D D' A d M s depth) L)
    (U : Field M) :
    ∃ z, Tendsto (fun i => coreAt p γ D D' A d M s depth i U) L (𝓝 z) := by
  by_cases u : Forest.flat p.r₀ U
  · obtain ⟨i,y,r,_⟩ := ad.exists
    obtain ⟨w,h,g,e⟩ := in_chart ((y.2.2 M r).1 _ u)
    obtain ⟨z,lz⟩ := t.value (p := p) (y.selected_data r (depth i)).2.2.2.1
      (ad.mono fun j k => ((k.1.selected_data k.2.1 _).chosen k.2.2).1)
      (ad.mono fun j k => ((k.1.selected_data k.2.1 _).chosen k.2.2).2.1) f h
    refine ⟨_,(lz.cexp.mul_const
      (determinant k (expPoint p.t w)/determinant k (1 : Field M))).congr' ?_⟩
    filter_upwards [ad] with j ⟨x,v,d⟩
    have m := x.selected_data v (depth j)
    rw [coreAt,m.1.inside u e,(m.chosen d).ratio h]
    rfl
  refine ⟨0,tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)⟩
  change (0 : ℂ) = reducedAt p (selected p γ D D' A d (s i) M (depth i)) U
  rw [reducedAt,Set.indicator_of_notMem (show U ∉ Laws.flatSet M p.r₀ from u)]

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
