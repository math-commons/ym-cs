import LiftWindow
import CoreRead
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

variable {f f' : Field M → ℂ} {g g' : Field N → ℂ} {ξ ξ' : ℂ} {t : ℝ}

lemma Track.quot (e : Track s t b f g ξ x) (d : Track s t b f' g' ξ' y) :
    Track s t b (fun U => f U/f' U) (fun U => g U/g' U) (ξ/ξ') (x+y) := by
  obtain ⟨Q,i,u⟩ := e
  obtain ⟨P,j,v⟩ := d
  refine ⟨fun z => Q z - P z,i.sub j,?_⟩
  intro z
  refine ⟨(norm_sub_le _ _).trans (add_le_add (u z).1 (v z).1),?_⟩
  rw [div_pow,(u z).2,(v z).2,Complex.exp_sub,div_mul_div_comm,div_mul_div_comm]

def shiftRatio (F : ℝ) (k : ℤ) (J : Laws M) (i : LawIndex) (U : Field M) :=
  (component J i U / component J .empty U) /
    (component (Laws.start M F k) i U / component (Laws.start M F k) .empty U)

lemma GoodLaw.quot (e : GoodLaw s t b x J J')
    (h : GoodLaw s t b x (Laws.start M F k) (Laws.start N F k)) (i : LawIndex) :
    ∃ ξ, Track s t b (shiftRatio F k J i) (shiftRatio F k J' i) ξ (4*x) := by
  obtain ⟨_,_,u⟩ := e i
  obtain ⟨_,_,v⟩ := e .empty
  obtain ⟨_,_,w⟩ := h i
  obtain ⟨_,_,q⟩ := h .empty
  rw [show 4*x = (x+x)+(x+x) by ring]
  exact ⟨_,(u.quot v).quot (w.quot q)⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
