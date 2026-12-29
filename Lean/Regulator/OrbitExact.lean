import TwinRoot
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

lemma Anchor.in_orbit (v : Anchor p J' (anchoredLog p J')) (w : ReadAt p γ D N F n J')
    (s : Rect M N) {u : AngleBox M p.c} (h : Presents p U u) :
    Complex.exp (anchoredLog p J' (pulledBox s u)) = J'.a (s.copy U)/J'.a 1 := by
  have e := v.square w s h
  rwa [halfValue,sq,← Complex.exp_add,add_halves] at e

lemma per_total (p : Setup l τ k) (J : Laws M) (u : AngleBox M p.c) :
    (Forest.count M : ℂ) * perLog p J u = anchoredLog p J u := by
  have h : (Forest.count M : ℂ) ≠ 0 := by exact_mod_cast (Forest.count_pos M).ne'
  rw [perLog,mul_div_cancel₀ _ h]

lemma orbit_exp (v : Anchor p J' (anchoredLog p J')) (w : ReadAt p γ D N F n J')
    (s : Rect M N) {u z : AngleBox M p.c} (i : Presents p U u) (j : Presents p U z) :
    Complex.exp ((Forest.count N:ℂ) *
      (perLog p J' (pulledBox s u) - perLog p J' (pulledBox s z))) = 1 := by
  rw [mul_sub,per_total,per_total,Complex.exp_sub]
  have a := (v.in_orbit w s i).trans (v.in_orbit w s j).symm
  rw [a,div_self (Complex.exp_ne_zero _)]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
