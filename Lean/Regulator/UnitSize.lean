import UnitWindow
import UnitError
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

def volumeNat (M : Shape) := Fintype.card (Site M)

lemma cast_vol (M : Shape) : (volumeNat M:ℝ) = Forest.count M := rfl

def coverProduct (M N : Shape) : Shape := fun j => M j * N j

lemma cover_vol (M N : Shape) :
    Forest.count (coverProduct M N) = Forest.count M * Forest.count N := by
  simp [Rect.count_map,coverProduct,prod_mul_distrib]

lemma product_cover (M N : Shape) : ∃ s : Rect M (coverProduct M N),
    s.degree = volumeNat N := by
  have s : Rect M (coverProduct M N) := fun _ => dvd_mul_right _ _
  have b := s.size
  rw [cover_vol] at b
  refine ⟨s,?_⟩
  have e : (s.degree:ℝ) = (volumeNat N:ℝ) :=
    mul_left_cancel₀ (Forest.count_pos M).ne' b.symm
  exact_mod_cast e

lemma product_reverse (M N : Shape) : ∃ s : Rect N (coverProduct M N),
    s.degree = volumeNat M := by
  rw [show coverProduct M N = coverProduct N M by funext j; exact mul_comm _ _]
  exact product_cover N M

def phaseLaw (p : Setup l τ k) (γ D F : ℝ) (n : ℕ) (i : LawIndex) (M : Shape) :=
  component (exampleLaw p γ D F n M) i 1

lemma valid_example (r : Along p (p.dataAt γ D)) (f : p.B ≤ F) (n : ℕ) (M : Shape) :
    ReadAt p γ D M F n (exampleLaw p γ D F n M) := by
  have a := realized_path r f n M
  rw [exampleLaw,dif_pos a]
  exact a.choose_spec

lemma PlainWindow.next (r : PlainWindow p γ D σ T₀) (h : T₀ ≤ T)
    (v : F ≤ exp (σ*T/2)) (s : Rect M N) (g : SideFloor 1 T M)
    (x : ReadAt p γ D M F n J) (y : ReadAt p γ D N F n J') (i : LawIndex) :
    Adjacent (Forest.count N * exp (-(σ*T))) ((component J i 1)^s.degree) (component J' i 1) := by
  have u := (r T h F v s g n x y i).atAngle 0 (by simpa using p.room.live.le)
  rw [Continuation.exp_zero,show s.copy 1 = 1 by rfl] at u
  simpa [Adjacent,YMCS.SignedCover.TiltDisk.Near] using u

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
