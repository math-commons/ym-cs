import WilsonDated
/-!
# Both parities of the Wilson kernel with the vacuum included
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

open Time
open scoped ComplexOrder
variable (C : Spatial N) (e : EvenBox N) (f : 1 ≤ β)


lemma once_front {x : ℤ} (u : 0 ≤ x) (v : x+x < (N 2).val) :
    Front N (move x once) := by
  simp [Front,once,move,retime]
  exact ⟨u,v⟩

lemma ridge_offset (x y d : ℤ) :
    pair β k (mark C) (move x once) (move d (move y once)) = ridge β k C (x+y+d) := by
  rw [move_move,pair_move,add_assoc,ridge]

lemma mean_left (x : ℤ) :
    pair β k (mark C) [] (move x once) = shapeMean β k C.toContour := by
  change Time.moment _ _ _ (move _ _) = _
  rw [moment_move,once_mean]

lemma mean_right (x : ℤ) :
    pair β k (mark C) (move x once) [] = shapeMean β k C.toContour := by
  rw [pair,reverse_move,once_reverse,List.append_nil,moment_move,once_mean]

include e f in
lemma wall (x d : ℤ) (u : 0 ≤ x) (v : x+x < (N 2).val) (p : d = 0 ∨ d = 1) :
    let W : Fin 2 → Tape ℤ := ![[], move x once]
    YMCS.Marked.LinkRP.formPositive (fun i j => pair β k (mark C) (W j) (move d (W i))) := by
  refine even_odd_form k (mark C) e f ![[], move x once] ?_ p
  intro i
  fin_cases i
  · exact fun z g => (List.not_mem_nil g).elim
  exact once_front u v

include e f in
theorem mean_real :
    conj (shapeMean β k C.toContour) = shapeMean β k C.toContour := by
  have s := wall (k:=k) C e f 0 0 le_rfl (by simp) (Or.inl rfl)
  have y : pair β k (mark C) [] (move 0 (move 0 once)) =
      conj (pair β k (mark C) (move 0 once) (move 0 [])) :=
    YMCS.Marked.LinkRP.adjoint_entry s 0 1
  rw [move_zero (move 0 once),move_zero [],mean_left,mean_right] at y
  exact y.symm

include e f in
theorem ridge_lower {u : ℤ} (a : 0 ≤ u) (b : u < (N 2).val) :
    0 ≤ ridge β k C u ∧ ‖shapeMean β k C.toContour‖ ^ 2 ≤ (ridge β k C u).re := by
  have z := wall (k:=k) C e f (u/2) (u%2) (by omega) (by omega) (by omega)
  have r : 0 ≤ pair β k (mark C) (move (u/2) once) (move (u%2) (move (u/2) once)) :=
    YMCS.Marked.LinkRP.diag_pos z 1
  have g :
      ‖pair β k (mark C) (move (u/2) once) []‖ ^2 ≤
      (Time.moment β k (mark C) []).re *
      (pair β k (mark C) (move (u/2) once) (move (u%2) (move (u/2) once))).re :=
    YMCS.Marked.LinkRP.schwarz z 0 1
  rw [mean_right,Time.moment_one _ _ _ e f,Complex.one_re,one_mul] at g
  rw [ridge_offset,show u/2+u/2+u%2=u by omega] at r g
  exact ⟨r,g⟩

#print axioms once_front
#print axioms ridge_offset
#print axioms mean_left
#print axioms mean_right
#print axioms wall
#print axioms mean_real
#print axioms ridge_lower
end YMCS.Torus.WilsonLoop.Profile
