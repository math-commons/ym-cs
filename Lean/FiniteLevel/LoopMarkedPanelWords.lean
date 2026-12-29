import LoopMarkedPanelCombine
/-!
# Any finite Wilson product as one measurement with full matrix ordering
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable

open scoped Matrix.Norms.L2Operator
open Matrix
namespace Panel
open Ink
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


def empty (N : Shape) : Family N 0 := ⟨Fin.elim0,Fin.elim0,ordinary _⟩

lemma empty_fn (U : Field N) : (Panel.empty N).fn U = 1 := by
  simp [Family.fn,Panel.empty,ordinary,Ink.closure,Color]

def width : List (Contour N) → ℕ
  | [] => 0
  | C :: L => C.word.length + width L

def words : ∀ L : List (Contour N), Family N (width L)
  | [] => Panel.empty N
  | C :: L => (single C).combine (words L)

variable (L : List (Contour N))

theorem words_fn (U : Field N) :
    (words L).fn U = (L.map (fun C => C.value U)).prod := by
  induction L with
  | nil => exact empty_fn U
  | cons C L ih =>
    change ((single C).combine (words L)).fn U = _
    rw [combine_fn,single_fn,ih,List.map_cons,List.prod_cons]

theorem words_valid : (words L).valid := by
  induction L with
  | nil =>
    intro G adm
    have h : (words ([] : List (Contour N))).mark G = G := by
      funext U
      rw [Family.mark,words_fn,List.map_nil,List.prod_nil,mul_one]
    rwa [h]
  | cons C L ih => exact combine_valid _ _ (single_valid C) ih

theorem words_count {A : ℝ}
    (h : ∀ C ∈ L, ∃ u, Multiplicity (ColourPath.bases C) u A) :
    ∃ u, Multiplicity (words L).origin u (L.length * A) := by
  induction L with
  | nil =>
    refine ⟨Fin.elim0,?_⟩
    intro j x
    simp [hitsAxis,width]
  | cons C L ih =>
    obtain ⟨u,v⟩ := h C (List.mem_cons_self ..)
    obtain ⟨s,t⟩ := ih fun D y => h D (List.mem_cons_of_mem _ y)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact ⟨_,combine_count (single C) (words L) (u:=u) v t⟩

#print axioms empty_fn
#print axioms words_fn
#print axioms words_valid
#print axioms words_count
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

