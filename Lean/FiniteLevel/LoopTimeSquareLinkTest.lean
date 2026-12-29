import LoopTimeDiagnostics
/-!
# Single-link spectral testing by two nonnegative finite Gram norms
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open Transfer CommonTime
namespace Grid
variable {G : Grid ℕ} {l : ℕ} {z : ℕ → ℤ} {μ : ℝ} {S : Data}

variable {D : RowsAt ℕ}

def squareExcess (G : Grid ℕ) (D : RowsAt ℕ) (μ : ℝ) (v : TestWord) (j : ℕ) : ℝ :=
  μ^2 * G.sizeAt D v j - G.slopeAt D v (fun _ => 0) j

lemma Consistent.square {φ : ℕ → ℕ} (r : G.Consistent l D) (e : StrictMono φ)
    (a : (G.along φ).HasLimit atTop l S) (v : TestWord) (μ : ℝ) :
    Tendsto (G.squareExcess D μ v ∘ φ) atTop (𝓝 (squareDeficit μ S v)) :=
  ((r.size e a v).const_mul (μ^2)).sub ((r e a).slope_zero v)

def Consistent.squared (r : G.Consistent l D) (p : 0 < μ) : G.Diagnostic l μ where
  value := G.squareExcess D μ
  limit := squareDeficit μ
  converges e a v := r.square e a v μ
  exact_gap A := A.squared_gap p

theorem square_criterion (d : G.Grows atTop) (r : G.Consistent l D) (p : 0 < μ) :
    G.Viable D (G.squareExcess D μ) ↔ G.GappedLimit l μ :=
  (r.squared p).selected d r

theorem every_square (d : G.Grows atTop) (r : G.Consistent l D) (p : 0 < μ) :
    G.Every l (HasGap μ) ↔ EventualBound (G.squareExcess D μ) :=
  (r.squared p).every d

theorem square_uncut (d : G.Grows atTop) (p : 0 < μ) :
    G.Viable (G.rowsAt l) (G.squareExcess (G.rowsAt l) μ) ↔ G.GappedLimit l μ :=
  square_criterion d (G.raw_consistent l) p

theorem square_cutoff {m : ℕ} (d : G.Grows atTop) (p : 0 < μ)
    (b : Tendsto G.beta atTop atTop)
    (c : ∀ᶠ j in atTop, Layer.Control (G.box j) (G.beta j) (l:ℤ) m m) :
    G.Viable (G.cutoffRows l m) (G.squareExcess (G.cutoffRows l m) μ) ↔ G.GappedLimit l μ :=
  square_criterion d (cutoff_consistent b c) p

theorem equivalent_tests (d : G.Grows atTop) (r : G.Consistent l D) (p : 0 < μ) :
    G.UniformSlab D μ ↔ EventualBound (G.squareExcess D μ) :=
  (every_slab d r).symm.trans (every_square d r p)

end Grid

#print axioms Grid.Consistent.square
#print axioms Grid.Consistent.squared
#print axioms Grid.square_criterion
#print axioms Grid.every_square
#print axioms Grid.square_uncut
#print axioms Grid.square_cutoff
#print axioms Grid.equivalent_tests

end YMCS.Torus.WilsonLoop.Time
