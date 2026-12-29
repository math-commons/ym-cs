import FlagPatch
/-!
# Rectangle area and balanced perimeter estimates in any signed time history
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

lemma read_drop (h : Tail N β k r δ)
    (t : Stamp N) (L : List (Layer N 2)) (C : Spatial N) (n : ℕ)
    (p : (probe h.1 β k t L).metric.d (route C.point C.word) 1 ≤
      n * amount (Real.sqrt (4*r)) δ) :
    ‖expectation β k (Layer.eval (insertion C t::L)) - expectation β k (Layer.eval L)‖ ≤
      n * amount (Real.sqrt (4*r)) δ := by
  rw [← trace_eq _ _ (trace_route C),← read_one β k t L]
  exact ((probe h.1 β k t L).detect_one _ _).trans p

lemma balanced (h : Tail N β k r δ) (u : 0 < r) (t : Stamp N)
    (L : List (Layer N 2)) {C : Spatial N} (p : C.balanced) :
    ‖expectation β k (Layer.eval (insertion C t::L)) - expectation β k (Layer.eval L)‖ ≤
      (C.word.length^2:ℕ) * amount (Real.sqrt (4*r)) δ :=
  read_drop h t L C _ (patch h u t L (Average.Patch.close C.point C.word p))

lemma rectangle (h : Tail N β k r δ) (u : 0 < r) (t : Stamp N)
    (L : List (Layer N 2)) (x : Plane.Base N) (a b : ℕ) :
    ‖expectation β k (Layer.eval (insertion (Spatial.box x a b) t::L)) -
      expectation β k (Layer.eval L)‖ ≤
        ((a*b:ℕ):ℝ) * amount (Real.sqrt (4*r)) δ := by
  let C := Spatial.box x a b
  apply read_drop h
  rw [route,box_word,Nat.cast_mul]
  refine (Average.commutator (randomLinks N) _ (all_faces h u t L) C.point
    (WilsonLoop.forward 0 a) (WilsonLoop.forward 1 b)).trans_eq ?_
  simp [WilsonLoop.forward]

#print axioms balanced
#print axioms rectangle

end Detour

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
