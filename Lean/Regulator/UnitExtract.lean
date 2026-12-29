import UnitExchange
import UnitFour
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

def low (n : ℕ) : ℕ+ := ⟨n+1,by omega⟩
def high (n : ℕ) : ℕ+ := ⟨n+2,by omega⟩

def extract (W : Shape → ℂ) (n : ℕ) :=
  alternate (W (tile4 (high n) (high n) (high n)))
    (W (tile4 (high n) (high n) (low n)))
    (W (tile4 (high n) (low n) (low n))) (W (tile4 (low n) (low n) (low n)))

lemma extract_exact (n : ℕ) (h : α ≠ 0) :
    extract (fun M => α ^ volumeNat M) n = α := by
  unfold extract
  apply alternate_same _ h
  simp [tile4_size,low,high]
  ring

lemma extract_paid {Z : Shape → ℂ} (n : ℕ)
    (e : ∀ M : Shape, SideFloor 1 n M → Forest.count M ≤ (n+2:ℝ)^3 → Adjacent A (W M) (Z M)) :
    Adjacent (8*A) (extract W n) (extract Z n) := by
  have a : (n:ℝ) ≤ (low n).val := by simp [low]
  have b : (n:ℝ) ≤ (high n).val := by simp [high]
  have c : ((low n).val:ℝ) ≤ n+2 := by simp [low]
  have d : ((high n).val:ℝ) ≤ n+2 := by simp [high]
  exact alternate_close (e _ (tile4_floor b b b) (tile4_bound d d d))
    (e _ (tile4_floor b b a) (tile4_bound d d c)) (e _ (tile4_floor b a a) (tile4_bound d c c))
    (e _ (tile4_floor a a a) (tile4_bound c c c))

lemma extract_pow (W : Shape → ℂ) (n k : ℕ) :
    extract (fun M => W M ^ k) n = extract W n ^ k := by
  unfold extract
  rw [alternate_pow]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
