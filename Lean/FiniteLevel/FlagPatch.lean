import FlagSquare
/-!
# One local error per exchanged plaquette in a Wilson contour
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open Torus.WilsonLoop Torus.WilsonLoop.Time MomentCap Mirror
open LatticePaths Torus.Vacuum Bridge Torus.WilsonLoop.Average
open scoped Matrix.Norms.L2Operator
namespace Detour
variable {β r d δ : ℝ} {k : ℤ} {e : Place N}

variable {t : Stamp N} {L : List (Layer N 2)}

variable {f g : States N} {n : ℕ}

lemma all_faces (h : Tail N β k r δ) (u : 0 < r) (t : Stamp N)
    (L : List (Layer N 2)) (x : Site N) (p q : Dir) :
    (randomLinks N).plaquette (probe h.1 β k t L).metric x p q ≤
      amount (Real.sqrt (4*r)) δ := by
  let A := randomLinks N
  let D := (probe h.1 β k t L).metric
  have s (i j : Dir) : A.plaquette D x i j = A.plaquette D x j i :=
    Test.symmetric _ _ _
  have z (i : Axis) : (i,true) = A.rev (i,false) := rfl
  rcases p with ⟨i,v⟩
  rcases q with ⟨j,w⟩
  change A.plaquette D x _ _ ≤ _
  cases v <;> cases w
  · exact one_square h u t L _ _ _
  · rw [s,z j,Links.flip]
    exact one_square h u t L _ _ _
  · rw [z i,Links.flip]
    exact one_square h u t L _ _ _
  · rw [z i,Links.flip,z j,Links.flip]
    exact one_square h u t L _ _ _

lemma patch (h : Tail N β k r δ) (u : 0 < r) (t : Stamp N)
    (L : List (Layer N 2)) (p : Average.Patch N f g n) :
    (probe h.1 β k t L).metric.d f g ≤ n * amount (Real.sqrt (4*r)) δ := by
  induction p with
  | same f => simp [InvariantDistance.zero]
  | flip _ ih => exact (Test.symmetric _ _ _).le.trans ih
  | @join f g w i j _ _ a b =>
    rw [Nat.cast_add,add_mul]
    exact ((probe h.1 β k t L).metric.triangle f g w).trans (add_le_add a b)
  | insert p q _ ih =>
    rw [InvariantDistance.right,InvariantDistance.left]
    exact ih
  | exchange x p q =>
    rw [Nat.cast_mul]
    exact commute _ _ (all_faces h u t L) x p q
  | close x p bal =>
    rw [Nat.cast_pow]
    exact (randomLinks N).fill _ x (amount_nn h u) p bal
      (fun _ _ i j => all_faces h u t L _ i j)

theorem estimate (h : Tail N β k r δ) (u : 0 < r) (t : Stamp N)
    (L : List (Layer N 2)) {A B : Spatial N} (p : Between A B n) :
    ‖expectation β k (Layer.eval (insertion A t::L)) -
      expectation β k (Layer.eval (insertion B t::L))‖ ≤ n * amount (Real.sqrt (4*r)) δ := by
  obtain ⟨f,g,a,b,e⟩ := p
  rw [← trace_eq f A a,← trace_eq g B b]
  exact ((probe h.1 β k t L).detect_one f g).trans (patch h u t L e)

#print axioms all_faces
#print axioms patch
#print axioms estimate

end Detour

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
