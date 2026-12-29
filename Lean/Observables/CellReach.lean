import CellCoarse

/-!
# Distances to prediction squares and to the parent corner
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Stokes
open Torus Torus.Cells TreeQuotient Finset
open scoped Classical
variable {X : Type} [AddCommGroup X] {M : Shape} {l : ℕ+}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
variable {β τ : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {C : Schur.Cov (fine l M)}

open Schur.Window
variable (D : Schur.Cov M)

open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Ward.Path Torus.Vacuum.Slice.Continuation.Combined.Axial YMCS.SpatialCost
open YMCS.Descent.First
variable {k : ℤ} {p : Setup l τ k} {y : Site M}
    {a b : Row M} {q r : ℝ} {N : Shape}

variable {γ J μ K : ℝ}


lemma signed_reach (x : Site M) (a : Axis × Bool) :
    dist (locate (x + TreeQuotient.signed (Prediction.d M) a)) (locate x) ≤ 1 := by
  obtain ⟨i,b⟩ := a
  cases b
  · exact (actualGrid M).hop x i
  have h := (actualGrid M).hop (x-Prediction.d M i) i
  rw [sub_add_cancel,dist_comm,sub_eq_add_neg] at h
  exact h

lemma word_reach (x : Site M) (w : TreeQuotient.Word Axis) :
    dist (locate (x + TreeQuotient.offset (Prediction.d M) w)) (locate x) ≤ w.length := by
  induction w generalizing x with
  | nil => simp [TreeQuotient.offset]
  | cons a w ih =>
    simp only [TreeQuotient.offset,List.map_cons,List.sum_cons,← add_assoc,
      List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (dist_triangle _ _ _).trans (add_le_add (ih _) (signed_reach x a))

lemma run_reach (x : Site M) (i : Axis) (n : ℕ) :
    dist (locate (x + n • Prediction.d M i)) (locate x) ≤ n := by
  simpa [walk] using trip (actualGrid M) x i (n:ℤ)

lemma square_reach (y : Site M) (i j : Axis) (v : Seeds l) {m n : ℕ}
    (hm : m ∈ range l.val) (hn : n ∈ range l.val) :
    dist (locate (location y i j v m n)) (locate (Cells.start l y)) ≤ 8*l.val := by
  have a : ((walks l v).length:ℝ) ≤ 6*l.val := by
    exact_mod_cast (MeanSeries.walk_length l v).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have b : (m:ℝ) ≤ l.val := Nat.cast_le.mpr (mem_range.mp hm).le
  have c : (n:ℝ) ≤ l.val := Nat.cast_le.mpr (mem_range.mp hn).le
  unfold location
  refine (dist_triangle _ _ _).trans ((add_le_add (run_reach _ i n)
    ((dist_triangle _ _ _).trans (add_le_add (run_reach _ j m)
      (word_reach (Cells.start l y) (walks l v))))).trans ?_)
  linarith only [a,b,c]

lemma cell_reach (x : Site (fine l M)) :
    dist (locate x) (locate (Cells.start l (parent l M x))) ≤ 3*l.val := by
  have h := distance_corner l x
  rw [Ward.Path.corner,Ward.Path.scaled (ratio_pos l).le,dist_comm,Ward.Path.ratio,
    inv_mul_le_iff₀ (by positivity),mul_comm] at h
  exact h

#print axioms signed_reach
#print axioms word_reach
#print axioms run_reach
#print axioms square_reach
#print axioms cell_reach

end YMCS.Descent.Stokes
