import LoopTimeTileDates
import LoopTimeStable
/-!
# A common empty interval for any finite schedule of real dates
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

open YMCS.Marked.FiniteLevel.Flow
variable {I : Type} {G : Grid I} {f : Filter I} (d : G.Grows f)
    (e : ∀ i, G.beta i = 4 / G.mesh i)

def Apart (x : ℝ) (w : Tape ℝ) :=
  ∀ q ∈ w, q.1 = 0 ∨ x ≤ |q.1|

lemma apart (w : Tape ℝ) : ∃ x, 0 < x ∧ x ≤ 1 ∧ Apart x w := by
  induction w with
  | nil => exact ⟨1,one_pos,le_rfl,by simp [Apart]⟩
  | cons q w ih =>
    obtain ⟨x,h,p,v⟩ := ih
    by_cases z : q.1 = 0
    · refine ⟨x,h,p,fun y a => ?_⟩
      rcases List.mem_cons.mp a with rfl|u
      · exact Or.inl z
      exact v y u
    refine ⟨min x |q.1|,lt_min h (abs_pos.mpr z),(min_le_left _ _).trans p,fun y a => ?_⟩
    rcases List.mem_cons.mp a with rfl|u
    · exact Or.inr (min_le_right _ _)
    exact (v y u).imp_right (fun r => (min_le_left _ _).trans r)

include d e
lemma clearance {x : ℝ} (v : 0 < x) {w : Tape ℝ} (h : Apart x w) :
    ∀ᶠ i in f, Spare (Strips.depth (G.beta i) x) (Model.spectators G w i) := by
  induction w with
  | nil => exact Eventually.of_forall fun i => by simp [Spare,Model.spectators,films,retime]
  | cons q w ih =>
    have p := ih (fun y r => h y (List.mem_cons_of_mem _ r))
    have g : ∀ᶠ i in f, (G.round i q.1 : Stamp (G.box i)) = 0 ∨
        Strips.depth (G.beta i) x + 1 ≤ (G.round i q.1 : Stamp (G.box i)).val := by
      rcases h q List.mem_cons_self with z|z
      · exact Eventually.of_forall fun i => Or.inl (by simp [Grid.round,z])
      exact (delayed d e v z).mono (fun _ b => Or.inr b)
    filter_upwards [p,g] with i s u A k
    change A ∈ insertion (G.loops i q.2) (G.round i q.1) :: Model.spectators G w i at k
    rcases List.mem_cons.mp k with rfl|k
    · exact u
    exact s A k

end Tile

#print axioms Tile.apart
#print axioms Tile.clearance

end YMCS.Torus.WilsonLoop.Time
