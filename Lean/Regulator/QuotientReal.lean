import QuotientSeries
import QuotientLift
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

variable {X : OutputSeries M} {Y : OutputSeries N} {i : LawIndex}

def realCost (X : OutputSeries M) (u : AngleSlot M → ℝ) :=
  (Scalar.value X u - Scalar.value X 0)/(Forest.count M:ℂ)

lemma compare_rows (q : QuantumRow p F J i X) (r : QuantumRow p F J' i Y)
    (h : GoodLaw s p.t p.c (Forest.count N*b) J J')
    (w : GoodLaw s p.t p.c (Forest.count N*b) (Laws.start M F k) (Laws.start N F k))
    (u : AngleBox M p.c) :
    ‖realCost X u.val - realCost Y (pulled s u.val)‖ ≤ 8*b := by
  obtain ⟨_,A,hA,m⟩ := q
  obtain ⟨_,B,_,l⟩ := r
  obtain ⟨ξ,E,t,g⟩ := h.quot w i
  have e (z : AngleBox M p.c) :
      ‖E z‖ ≤ 4*(Forest.count N*b) ∧
      (A*Complex.exp (Scalar.value X z.val))^s.degree =
       B*Complex.exp (Scalar.value Y (pulledBox s z).val)*ξ*Complex.exp (E z) := by
    rw [← m,← l]
    exact g z
  have y := track_bound (d := s.degree) (cube_series p X)
    ((cube_series p Y).comp (pulled_cont s)) t hA e u
  simp only [Function.comp_apply,cover_base] at y
  apply unit_log (s := s)
  exact y.trans_eq (by ring)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
