import LoopTimeChargeWordPresent
/-!
# The two spectral legs lie strictly off the current plane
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

def spectatorDates (w v : List (Fin (2*k))) (s : ℝ≥0) :=
  reverse (dates w) ++ move (s:ℝ) (dates v)

lemma dates_pos (w : List (Fin (2*k))) : ∀ z ∈ dates w, 0 < z.1 := by
  induction w with
  | nil => simp [dates]
  | cons m w ih =>
    intro z e
    rw [dates] at e
    obtain ⟨u,p,rfl⟩ := List.mem_map.mp e
    rcases List.mem_cons.mp p with rfl|a
    · exact add_pos_of_nonneg_of_pos le_rfl zero_lt_one
    exact add_pos (ih u a) zero_lt_one

lemma spectators_away (w v : List (Fin (2*k))) (s : ℝ≥0) :
    ∀ z ∈ spectatorDates w v s, z.1 ≠ 0 := by
  intro z e
  rcases List.mem_append.mp e with q|q
  · obtain ⟨u,p,rfl⟩ := List.mem_map.mp q
    exact neg_ne_zero.mpr (dates_pos w u p).ne'
  obtain ⟨u,p,rfl⟩ := List.mem_map.mp q
  exact (add_pos_of_pos_of_nonneg (dates_pos v u p) s.2).ne'

lemma dates_grid {j : I} (h : G.loops j i = Spatial.winding (G.box j) 1)
    (w : Tape ℝ) (r : ℝ → ℝ) (U : Field (G.box j)) :
    evaluateDates G i w r j U = spatialRow (gridRow G j (retime r w)) U := by
  simp [evaluateDates,gridRow,spatialRow,retime,h,Function.comp_def]

lemma spatialRow_real (w : SpinDates N) (U : Field N) :
    conj (spatialRow w U) = spatialRow w U := by
  simp [spatialRow,map_list_prod,reading_real,Function.comp_def]

end Charge

#print axioms Charge.dates_pos
#print axioms Charge.spectators_away
#print axioms Charge.dates_grid
#print axioms Charge.spatialRow_real

end YMCS.Torus.WilsonLoop.Time
