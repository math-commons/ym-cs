import LoopTimePatch
/-!
# Area cost of reroutings and shrinking rectangles, independently of the unchanged contour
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

open scoped Matrix.Norms.L2Operator
open Average MomentCap
variable {β r : ℝ} {k : ℤ} {m n : ℕ}

variable {U : Field N} (h : 0 < r) (a : admitted r U ≠ 0) (t : Stamp N)

include h a in
lemma patch_bound {f g : States N} (u : Average.Patch N f g n) :
    (point (slice t U)).d f g ≤ n * Real.sqrt (4*r) := by
  induction u with
  | same f => simp [InvariantDistance.zero]
  | flip _ ih => rw [symmetric_point]; exact ih
  | @join f g j i k _ _ ih ik =>
    rw [Nat.cast_add,add_mul]
    exact ((point _).triangle f g j).trans (add_le_add ih ik)
  | insert p q _ ih =>
    rw [InvariantDistance.right,InvariantDistance.left]
    exact ih
  | exchange x p q =>
    rw [Nat.cast_mul]
    exact Average.commute _ _ (area_side h a t) x p q
  | close x p bal =>
    rw [Nat.cast_pow]
    exact (randomLinks N).fill (point _) x (Real.sqrt_nonneg _) p bal
      (fun _ _ i j => area_side h a t _ i j)

include h a in
theorem between_bound {A B : Spatial N} (u : Between A B n) :
    ‖(insertion A t).fn U - (insertion B t).fn U‖ ≤ n * Real.sqrt (4*r) := by
  obtain ⟨f,g,p,q,w⟩ := u
  change ‖A.eval _ - B.eval _‖ ≤ _
  rw [← p,← q]
  exact (Average.trace_bound _ _ _).trans (patch_bound h a t w)

include h a in
theorem rectangle_bound (x : Plane.Base N) (b c : ℕ) :
    ‖(insertion (Spatial.box x b c) t).fn U - 1‖ ≤
      ((b*c:ℕ):ℝ) * Real.sqrt (4*r) := by
  let C := Spatial.box x b c
  have e : (point (slice t U)).d (route C.point C.word) 1 ≤
      ((b*c:ℕ):ℝ) * Real.sqrt (4*r) := by
    rw [route,box_word,Nat.cast_mul]
    refine (Average.commutator (randomLinks N) _ (area_side h a t) C.point
      (WilsonLoop.forward 0 b) (WilsonLoop.forward 1 c)).trans_eq ?_
    simp [WilsonLoop.forward]
  have z := (Average.trace_bound _ _ _).trans e
  rw [trace_route] at z
  have w : Average.trace (1 : States N) (slice t U) = 1 := by
    norm_num [Average.trace,Matrix.trace_fin_two]
  rw [w] at z
  exact z

include h a in
theorem balanced_bound {A : Spatial N} (u : A.balanced) :
    ‖(insertion A t).fn U - 1‖ ≤ (A.word.length^2:ℕ) * Real.sqrt (4*r) := by
  have e := patch_bound h a t (Average.Patch.close A.point A.word u)
  have z := (Average.trace_bound _ _ _).trans e
  rw [trace_route] at z
  have w : Average.trace (1 : States N) (slice t U) = 1 := by
    norm_num [Average.trace,Matrix.trace_fin_two]
  rw [w] at z
  exact z

#print axioms patch_bound
#print axioms between_bound
#print axioms rectangle_bound
#print axioms balanced_bound

end YMCS.Torus.WilsonLoop.Time
