import LoopMarkedPanelScheme
/-!
# Testing a general marked insertion only on squarefree monomials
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


open Square
variable (U : Finset (Fin m)) (F G : Series (Fin m))

lemma past_support {k : Fin m →₀ ℕ} (h : k ≤ Square.key U) :
    Square.key k.support = k := by
  ext i
  simp only [Square.key_at,Finsupp.mem_support_iff]
  have x := h i
  rw [Square.key_at] at x
  split_ifs at * <;> omega

theorem split_entry :
    entry (Square.key U) (F*G) =
      ∑ V : Finset (Fin m), entry (Square.key V) F *
        entry (Square.key U) (atom (Square.key V) 1 * G) := by
  let f (k : Fin m →₀ ℕ) := entry k F * entry (Square.key U) (atom k 1 * G)
  have h : High.below (Square.key U) ⊆ univ.image Square.key := by
    intro k hk
    exact mem_image.mpr ⟨_,mem_univ _,past_support U ((High.below_iff _ _).mp hk)⟩
  have x : ∑ V : Finset (Fin m), f (Square.key V) =
      ∑ k ∈ univ.image Square.key, f k := (sum_image Square.key_unique.injOn).symm
  rw [High.entry_product]
  refine Eq.trans ?_ ((sum_subset h ?_).trans x.symm)
  · apply sum_congr rfl
    intro k hk
    dsimp only [f]
    rw [High.atom_part,if_pos ((High.below_iff _ _).mp hk),one_mul]
  intro k _ hk
  dsimp only [f]
  rw [High.atom_part,if_neg (mt (High.below_iff _ _).mpr hk),mul_zero]

#print axioms past_support
#print axioms split_entry
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

