import IntervalScale
open Filter Topology Finset
open scoped Classical
namespace YMCS.AnalyticHistory.Powers
noncomputable section
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution
open Ward Ward.Path Ward.Link Torus Torus.Cells
variable {H M V : Shape} {s D L F : ℝ} (h : 0 < s)
    {l : ℕ+} {b : ℕ} (B : Site V → Site H)

variable (P : Map (fine l H) H) (Q : Map H V)


lemma from_product (r : Room l D) {n : ℕ} (x : Product l h D n B Q) :
    Tested h (input s D n) (rate l n) Q := by
  have e : H = fine (factor l n) V := by
    funext i
    apply Subtype.ext
    exact x.size i
  subst H
  have a : B = Cells.start (factor l n) := by
    funext y i
    apply ZMod.val_injective
    rw [x.start,Cells.start_val]
    rfl
  subst B
  have b : Q.dest = parent (factor l n) V := by
    funext y i
    apply ZMod.val_injective
    rw [x.dest,parent_val]
    rfl
  refine .of_rows (factor l n) (rate_eq _ _).le (links Q) ?_ ?_ Q b rfl
  · intro c y i
    exact (x.bounds.link ((y,i),c)).trans (link_cost h r n)
  · intro c y i j
    exact (x.bounds.face (((y,i),c),j)).trans_eq (face_cost _ _ _ _)

theorem local_tests (r : Room l D) {N : ℕ} {G : ℕ → Shape} (R : ∀ i, Map (G i) (G (i+1)))
    (steps : ∀ i < N, Local l s D (R i)) (n : ℕ) :
    ∀ j ≤ N, ∀ i, ∀ a : i ≤ j, j-i = n →
      Tested h (input s D n) (rate l n) (pieceMap R i j a) := by
  intro j v i a e
  subst n
  obtain ⟨f,w⟩ := iterate h r.nn R steps j v i a
  exact from_product h f _ r w
end
end YMCS.AnalyticHistory.Powers
