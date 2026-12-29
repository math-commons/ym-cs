import LoopTimeChargeWordSpectators
/-!
# Two spectral legs and a central spin insertion on the common filter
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

namespace Charge
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ} {t : ℝ≥0}

variable {i m : ℕ}

open Transfer

lemma row_match {j : I} (h : G.loops j i = Spatial.winding (G.box j) 1)
    (w v : List (Fin (2*k))) (s : ℝ≥0) (m : ℕ) :
    mirror k
      (fun r j U => reading (G.loops j i) (G.round j (r 0)) (wilsonPoly m) U *
        evaluateDates G i (dates w) r j U)
      (fun r => evaluateDates G i (dates v) (fun t => r (t+s))) j =
      spinSample G k m (spectatorDates w v s) j := by
  rw [mirror,spinSample]
  apply congrArg
  funext U
  have z : G.round j 0 = 0 := by simp [Grid.round]
  simp only [map_mul,neg_zero,z,h,Int.cast_zero,reading_real,dates_grid h,spatialRow_real]
  simp [spectatorDates,spatialRow,gridRow,reverse,move,retime,mul_assoc]

theorem row_pair (h : G.HasLimit f k S) (a : Winds G f i)
    (w v : List (Fin (2*k))) (s : ℝ≥0) (m : ℕ) :
    Tendsto (spinSample G k m (spectatorDates w v s)) f
      (𝓝 ⟪operator A i (wilsonPoly m) (wordState A i w),A.flow.T s (wordState A i v)⟫_ℂ) := by
  refine (Presents.pairing h ((presents_word A G i w).polynomial i (wilsonPoly m))
    ((presents_word A G i v).shift s)).congr' ?_
  exact a.mono fun j p => row_match p w v s m

end Charge

#print axioms Charge.row_match
#print axioms Charge.row_pair

end YMCS.Torus.WilsonLoop.Time
