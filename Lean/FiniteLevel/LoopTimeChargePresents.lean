import LoopTimeChargeRowLimit
/-!
# Exact representations of finite linear combinations of Wilson histories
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

abbrev ObservableAt (G : Grid I) := (ℝ → ℝ) → ∀ j, Field (G.box j) → ℂ

def observedAt (G : Grid I) (u : History) : ObservableAt G :=
  fun r j => Time.read (G.loops j) (retime (G.round j ∘ r) u.word)

inductive Presents (G : Grid I) : E → ObservableAt G → Prop where
  | atom (u : History) : Presents G (A.state u) (observedAt G u)
  | add {x y : E} {F H : ObservableAt G} : Presents G x F → Presents G y H →
      Presents G (x+y) (F+H)
  | scale (c : ℂ) {x : E} {F : ObservableAt G} : Presents G x F → Presents G (c • x) (c • F)

namespace Presents
variable {A} {x y : E} {F H : ObservableAt G}

lemma cont (u : Presents A G x F) (r : ℝ → ℝ) (j : I) : Continuous (F r j) := by
  induction u with
  | atom => exact read_cont _ _
  | add _ _ a b => exact a.add b
  | scale c _ a => exact (continuous_const (y:=c)).smul a

lemma shift (u : Presents A G x F) (t : ℝ≥0) :
    Presents A G (A.flow.T t x) (fun r => F (fun s => r (s+t))) := by
  induction u with
  | atom v =>
    rw [A.shift]
    have e : observedAt G (later t v) =
        fun r => observedAt G v (fun s => r (s+t)) := by
      funext r j
      simp only [observedAt,later,move,retime_retime,Function.comp_def]
    rw [← e]
    exact .atom _
  | add _ _ a b => rw [map_add];exact .add a b
  | scale c _ a => rw [map_smul];exact .scale c a

end Presents
end Charge

#print axioms Charge.Presents.cont
#print axioms Charge.Presents.shift

end YMCS.Torus.WilsonLoop.Time
