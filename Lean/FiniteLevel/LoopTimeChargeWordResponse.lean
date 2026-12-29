import LoopTimeChargeWordPair
/-!
# The entire spectral autocorrelation of a word from one angular derivative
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

def wordResponse (G : Grid I) (m : Fin (2*k)) (w : List (Fin (2*k))) (n : ℕ) :=
  rowSample G k (m.val+1) (spectatorDates w (m::w) (1+n))

lemma word_identity (i : ℕ) (m : Fin (2*k)) (w : List (Fin (2*k))) (n : ℕ) :
    ⟪operator A i (wilsonPoly (m.val+1)) (wordState A i w),
      A.flow.T (1+n) (wordState A i (m::w))⟫_ℂ =
    ⟪wordState A i (m::w),(reduced A.flow).T n (wordState A i (m::w))⟫_ℂ := by
  rw [Submodule.coe_inner,reduced_apply,A.flow.law,← A.flow.symm,word_cons]

theorem word_response (h : G.HasLimit f k S) (a : Winds G f i)
    (e : Tendsto (lengthOverBeta G) f atTop) (m : Fin (2*k))
    (w : List (Fin (2*k))) (n : ℕ) :
    Tendsto (wordResponse G m w n) f
      (𝓝 (-((m.val+1:ℕ):ℝ) * (⟪wordState A i (m::w),
        (reduced A.flow).T n (wordState A i (m::w))⟫_ℂ).re)) := by
  rw [← word_identity A i m w n]
  exact row_limit h.grows e (spectators_away _ _ _) (row_pair A h a w (m::w) _ _)

end Charge

#print axioms Charge.word_identity
#print axioms Charge.word_response

end YMCS.Torus.WilsonLoop.Time
