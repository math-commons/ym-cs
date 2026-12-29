import UnitSize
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

def exchangeCost (M N : Shape) (σ T : ℝ) :=
  2 * Forest.count M * Forest.count N * exp (-(σ*T))

def Exchanged (W : Shape → ℂ) (σ T : ℝ) :=
  ∀ M N, SideFloor 1 T M → SideFloor 1 T N →
    Adjacent (exchangeCost M N σ T) (W M ^ volumeNat N) (W N ^ volumeNat M)

lemma PlainWindow.cross (r : PlainWindow p γ D σ T₀) (h : T₀ ≤ T)
    (v : F ≤ exp (σ*T/2)) (d : Along p (p.dataAt γ D)) (f : p.B ≤ F)
    (x : ReadAt p γ D M F n J) (y : ReadAt p γ D N F n J') (i : LawIndex)
    (u : SideFloor 1 T M) (w : SideFloor 1 T N) :
    Adjacent (exchangeCost M N σ T)
      (component J i 1 ^ volumeNat N) (component J' i 1 ^ volumeNat M) := by
  obtain ⟨s,m⟩ := product_cover M N
  obtain ⟨s',m'⟩ := product_reverse M N
  have a := valid_example d f n (coverProduct M N)
  have e := (r.next h v s u x a i).trans (r.next h v s' w y a i).rev
  rw [m,m',cover_vol] at e
  exact e.weaken (by unfold exchangeCost; exact le_of_eq (by ring))

lemma PlainWindow.exchange (r : PlainWindow p γ D σ T₀) (h : T₀ ≤ T)
    (v : F ≤ exp (σ*T/2)) (d : Along p (p.dataAt γ D)) (f : p.B ≤ F)
    (n : ℕ) (i : LawIndex) :
    Exchanged (phaseLaw p γ D F n i) σ T :=
  fun M N => r.cross h v d f (valid_example d f n M) (valid_example d f n N) i

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
