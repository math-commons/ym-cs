import MeanArea
/-!
# Composing area estimates under insertion into otherwise unrestricted paths
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Average
open LatticePaths Vacuum Bridge
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap
variable {N : Shape} {d : ℕ} {β : ℝ} {l : ℕ}


abbrev route (x : Site N) (p : List Dir) := (randomLinks N).along x p

inductive Patch (N : Shape) : States N → States N → ℕ → Prop where
  | same (f : States N) : Patch N f f 0
  | flip {f g : States N} {m : ℕ} : Patch N f g m → Patch N g f m
  | join {f g h : States N} {m k : ℕ} :
      Patch N f g m → Patch N g h k → Patch N f h (m+k)
  | insert {f g : States N} {m : ℕ} (p q : States N) :
      Patch N f g m → Patch N (p*f*q) (p*g*q) m
  | exchange (x : Site N) (p q : List Dir) :
      Patch N (route x (p++q)) (route x (q++p)) (p.length*q.length)
  | close (x : Site N) (p : List Dir) (bal : (links (1:Field N)).balanced p) :
      Patch N (route x p) 1 (p.length^2)

variable {f g : States N} {m : ℕ}

lemma Patch.bound (u : Patch N f g m)
    (e : (N 2).val = Wall.twice d + 1) (a : Ready N β (l:ℤ) 0 0) :
    (metric (law e a)).d f g ≤ m * Real.sqrt (2 * motion β 4) := by
  induction u with
  | same f => simp [InvariantDistance.zero]
  | flip _ ih => rw [swap]; exact ih
  | @join f g h i j _ _ ih ij =>
    rw [Nat.cast_add,add_mul]
    exact ((metric _).triangle f g h).trans (add_le_add ih ij)
  | insert p q _ ih =>
    rw [InvariantDistance.right,InvariantDistance.left]
    exact ih
  | exchange x p q =>
    rw [Nat.cast_mul]
    exact commute _ _ (all_faces e a) x p q
  | close x p bal =>
    rw [Nat.cast_pow]
    exact (randomLinks N).fill (metric (law e a)) x (Real.sqrt_nonneg _) p bal
      (fun _ _ i j => all_faces e a _ i j)

def trace (f : States N) (X : Plane.Links N) := (f X).val.trace / 2

def Between (A B : Spatial N) (m : ℕ) :=
  ∃ f g : States N, trace f = A.eval ∧ trace g = B.eval ∧ Patch N f g m

lemma trace_route (C : Spatial N) : trace (route C.point C.word) = C.eval := by
  funext X
  rw [trace,route,evaluate]
  rfl

lemma between_routes {A B : Spatial N}
    (h : Patch N (route A.point A.word) (route B.point B.word) m) :
    Between A B m := ⟨_,_,trace_route A,trace_route B,h⟩

lemma trace_bound (f g : States N) (X : Plane.Links N) :
    ‖trace f X - trace g X‖ ≤ op.d (f X) (g X) := half_trace_diff _ _

#print axioms Patch.bound
#print axioms trace_route
#print axioms between_routes
#print axioms trace_bound

end YMCS.Torus.WilsonLoop.Average
