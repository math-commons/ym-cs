import LoopMarkedEdgeRow

/-!
# Exact first color row for each path and cancellation on the tree
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
open Prediction

open LatticePaths
variable (W : CoreForm E t 0)

def wordRow (x : Site (fine l M)) : List Dir → Map (Free l M)
  | [] => 0
  | (a,false)::p =>
    edgeRow W (x,a) + wordRow (x + d (fine l M) a) p
  | (a,true)::p =>
    -(edgeRow W (x - d (fine l M) a,a)) + wordRow (x + -d (fine l M) a) p

def loopRow (C : Contour (fine l M)) := wordRow W C.point C.word

include mv

theorem word_jet (x : Site (fine l M)) (p : List Dir) :
    HasRow ε (fun X => (links (displaced W ε X)).along x p) (wordRow W x p) := by
  induction p generalizing x with
  | nil => exact initial
  | cons a p ih =>
    rcases a with ⟨a,c⟩
    cases c
    · exact (edge_jet mv W (x,a)).mul (ih (x+d (fine l M) a))
    · exact (edge_jet mv W (x-d (fine l M) a,a)).inv.mul (ih (x + -d (fine l M) a))

theorem loop_jet (C : Contour (fine l M)) :
    HasRow ε (fun X => C.hol (displaced W ε X)) (loopRow W C) :=
  word_jet mv W C.point C.word

theorem word_covariance (x y : Site (fine l M)) (p q : List Dir) (i j a c : Color)
    (hr : 0 < r) :
    let P := wordRow W x p
    let Q := wordRow W y q
    (∫ X, Colour.lie (ε • P X) i j * Colour.lie (ε • Q X) a c ∂product (Free l M) r) =
      ((ε^2 * factor r * pairing P Q : ℝ) : ℂ) * casimir i j a c :=
  (word_jet mv W x p).integrated (word_jet mv W y q) hr i j a c

#print axioms word_jet
#print axioms loop_jet
#print axioms word_covariance
end YMCS.Torus.WilsonLoop.Marked.Ball

