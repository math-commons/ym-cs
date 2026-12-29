import SharpSquare
/-!
# The area price for a spatial Wilson edit with arbitrary unchanged links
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

namespace Sharp
open LocalDet Vacuum.Forest
variable {c D : ℝ} {A B : Layer N i}
variable {f g : States N} {n : ℕ}

lemma all_faces (o : EvenBox N) (P : Prices 1 D) (b₀ : 4 ≤ β) (w₀ : Funded N β k D c) (t : Stamp N)
    (L : List (Layer N 2)) (x : Site N) (p q : Dir) :
    (randomLinks N).plaquette (probe o β k t L).metric x p q ≤
      rate β c := by
  let A := randomLinks N
  let D := (probe o β k t L).metric
  have s (i j : Dir) : A.plaquette D x i j = A.plaquette D x j i :=
    Test.symmetric _ _ _
  have z (i : Axis) : (i,true) = A.rev (i,false) := rfl
  rcases p with ⟨i,v⟩
  rcases q with ⟨j,w⟩
  change A.plaquette D x _ _ ≤ _
  cases v <;> cases w
  · exact forward_cost o P b₀ w₀ t L _ _ _
  · rw [s,z j,Links.flip]
    exact forward_cost o P b₀ w₀ t L _ _ _
  · rw [z i,Links.flip]
    exact forward_cost o P b₀ w₀ t L _ _ _
  · rw [z i,Links.flip,z j,Links.flip]
    exact forward_cost o P b₀ w₀ t L _ _ _

lemma patch (o : EvenBox N) (P : Prices 1 D) (b₀ : 4 ≤ β) (w₀ : Funded N β k D c) (t : Stamp N)
    (L : List (Layer N 2)) (p : Average.Patch N f g n) :
    (probe o β k t L).metric.d f g ≤ n * rate β c := by
  induction p with
  | same f => simp [InvariantDistance.zero]
  | flip _ ih => exact (Test.symmetric _ _ _).le.trans ih
  | @join f g w i j _ _ a b =>
    rw [Nat.cast_add,add_mul]
    exact ((probe o β k t L).metric.triangle f g w).trans (add_le_add a b)
  | insert p q _ ih =>
    rw [InvariantDistance.right,InvariantDistance.left]
    exact ih
  | exchange x p q =>
    rw [Nat.cast_mul]
    exact commute _ _ (all_faces o P b₀ w₀ t L) x p q
  | close x p bal =>
    rw [Nat.cast_pow]
    exact (randomLinks N).fill _ x (rate_nn β c) p bal
      (fun _ _ i j => all_faces o P b₀ w₀ t L _ i j)

theorem estimate (o : EvenBox N) (P : Prices 1 D) (b₀ : 4 ≤ β) (w₀ : Funded N β k D c) (t : Stamp N)
    (L : List (Layer N 2)) {A B : Spatial N} (p : Between A B n) :
    ‖expectation β k (Layer.eval (insertion A t::L)) -
      expectation β k (Layer.eval (insertion B t::L))‖ ≤ n * rate β c := by
  obtain ⟨f,g,a,b,e⟩ := p
  rw [← trace_eq f A a,← trace_eq g B b]
  exact ((probe o β k t L).detect_one f g).trans (patch o P b₀ w₀ t L e)

#print axioms all_faces
#print axioms patch
#print axioms estimate

lemma read_drop (o : EvenBox N)
    (t : Stamp N) (L : List (Layer N 2)) (C : Spatial N) (n : ℕ)
    (p : (probe o β k t L).metric.d (route C.point C.word) 1 ≤
      n * rate β c) :
    ‖expectation β k (Layer.eval (insertion C t::L)) - expectation β k (Layer.eval L)‖ ≤
      n * rate β c := by
  rw [← trace_eq _ _ (trace_route C),← read_one β k t L]
  exact ((probe o β k t L).detect_one _ _).trans p

lemma balanced (o : EvenBox N) (P : Prices 1 D) (b₀ : 4 ≤ β) (w₀ : Funded N β k D c) (t : Stamp N)
    (L : List (Layer N 2)) {C : Spatial N} (p : C.balanced) :
    ‖expectation β k (Layer.eval (insertion C t::L)) - expectation β k (Layer.eval L)‖ ≤
      (C.word.length^2:ℕ) * rate β c :=
  read_drop o t L C _ (patch o P b₀ w₀ t L (Average.Patch.close C.point C.word p))

lemma rectangle (o : EvenBox N) (P : Prices 1 D) (b₀ : 4 ≤ β) (w₀ : Funded N β k D c) (t : Stamp N)
    (L : List (Layer N 2)) (x : Plane.Base N) (a b : ℕ) :
    ‖expectation β k (Layer.eval (insertion (Spatial.box x a b) t::L)) -
      expectation β k (Layer.eval L)‖ ≤
        ((a*b:ℕ):ℝ) * rate β c := by
  let C := Spatial.box x a b
  apply read_drop o
  rw [route,box_word,Nat.cast_mul]
  refine (Average.commutator (randomLinks N) _ (all_faces o P b₀ w₀ t L) C.point
    (WilsonLoop.forward 0 a) (WilsonLoop.forward 1 b)).trans_eq ?_
  simp [WilsonLoop.forward]

#print axioms balanced
#print axioms rectangle


end Sharp
end Detour

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
