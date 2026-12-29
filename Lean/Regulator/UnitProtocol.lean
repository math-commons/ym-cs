import UnitInlet
import NewtonBound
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
def Reads (R F A : ℝ) (α : ℂ) (f : Shape → ℝ) (Q : Shape → ℂ) :=
  ∀ M, WindowSize R (8*R^3) F M →
    Adjacent A (α^volumeNat M * Q M) (Complex.exp (f M:ℂ))

lemma Reads.restricted (h : Reads R F A α f₀ Q₀) :
    Reads R F A α f₀ (inlet R F Q₀) := by
  intro M w
  rw [inlet,if_pos w]
  exact h M w

lemma Reads.site (h : Reads R F A α f₀ Q₀) (u : FitsIndex R F) (v : α ≠ 0) :
    Adjacent (8*A) (α*siteFactor R F Q₀) (Complex.exp (displace R F Q₀ α:ℂ)) :=
  calibrated v (phase_extraction _ v (fun M x y => h.restricted M (index_window u x y))) rfl

lemma reference_floor (u : FitsIndex R F) :
    R^3*F^3 ≤ Forest.count (reference ⌈R*F⌉₊) := by
  have w := reference_index u
  have v : 0 ≤ R*F := le_trans (by norm_num : (0:ℝ) ≤ 3) u
  rw [← mul_pow,Bridge.Chart.count_three,pow_succ,sq]
  exact mul_le_mul (mul_le_mul (w.1 _) (w.1 _) v (by positivity)) (w.1 _)
    v (by positivity)

lemma Reads.size (h : Reads R F A α f₀ Q₀) (u : FitsIndex R F) (v : α ≠ 0)
    (q : 0 < R) (e : |f₀ (reference ⌈R*F⌉₊)| ≤ B) (z : A ≤ 1) :
    |displace R F Q₀ α| * F^3 ≤ (1+B)/R^3 := by
  have t := direction_size v (h.restricted _ (reference_index u))
  rw [le_div_iff₀ (by positivity),mul_assoc,mul_comm (F^3)]
  exact (mul_le_mul_of_nonneg_left (reference_floor u) (abs_nonneg _)).trans
    (t.trans (add_le_add z e))

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
