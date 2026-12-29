import LoopTimeChargeMirrorLimit
/-!
# Exact unit-delay words represent ordered strings of normalized character insertions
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

def dates : List (Fin (2*k)) → Tape ℝ
  | [] => []
  | m :: w => move 1 ((0,m.val+1) :: dates w)

def evaluateDates (G : Grid I) (i : ℕ) (w : Tape ℝ) : ObservableAt G :=
  fun r j U => (w.map fun z => reading (G.loops j i) (G.round j (r z.1))
    (wilsonPoly z.2) U).prod

lemma evaluate_cons (G : Grid I) (i : ℕ) (m : Fin (2*k)) (w : List (Fin (2*k))) :
    evaluateDates G i (dates (m::w)) = fun r j U =>
      reading (G.loops j i) (G.round j (r (0+1))) (wilsonPoly (m.val+1)) U *
        evaluateDates G i (dates w) (fun s => r (s+1)) j U := by
  funext r j U
  simp [dates,evaluateDates,move,retime,Function.comp_def]

lemma word_cons (i : ℕ) (m : Fin (2*k)) (w : List (Fin (2*k))) :
    (wordState A i (m::w) : E) =
      A.flow.T 1 (operator A i (wilsonPoly (m.val+1)) (wordState A i w)) := by
  rw [wordState_cons,reduced_apply,letter]
  change A.flow.T 1 (Transfer.project A.flow _) = _
  exact propagate_project A.flow zero_lt_one _

lemma presents_word (G : Grid I) (i : ℕ) (w : List (Fin (2*k))) :
    Presents A G (wordState A i w:E) (evaluateDates G i (dates w)) := by
  induction w with
  | nil =>
    rw [wordState_nil,ground,project_mem _ (invariant_mem _ A.fixed)]
    exact .atom empty
  | cons m w ih =>
    rw [word_cons,evaluate_cons]
    simpa only [NNReal.coe_one] using! (ih.polynomial i (wilsonPoly (m.val+1))).shift 1

end Charge

#print axioms Charge.evaluate_cons
#print axioms Charge.word_cons
#print axioms Charge.presents_word

end YMCS.Torus.WilsonLoop.Time
