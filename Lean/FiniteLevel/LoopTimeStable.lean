import LoopTimeDetour
import LoopTimeIncrement
/-!
# Small-area edits agree as operators on the full space of time-dependent states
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

variable [CompleteSpace E]
namespace Model

variable (A : Model S E) {i j : ℕ}

lemma test_eq (h : ∀ w, S ((0,i)::w) = S ((0,j)::w)) : A.M i = A.M j := by
  apply ContinuousLinearMap.ext_on A.basis.total
  rintro _ ⟨x,rfl⟩
  apply A.basis.ext
  intro y
  rw [A.insert,A.insert,A.basis.inner,A.basis.inner]
  simp only [overlap,History.mark,put,reverse,retime_cons,neg_zero,List.cons_append]
  exact h _

lemma test_one (h : ∀ w, S ((0,i)::w) = S w) : A.M i = 1 := by
  apply ContinuousLinearMap.ext_on A.basis.total
  rintro _ ⟨x,rfl⟩
  apply A.basis.ext
  intro y
  change ⟪A.M i (A.state x),A.state y⟫_ℂ = ⟪A.state x,A.state y⟫_ℂ
  rw [A.insert,A.basis.inner,A.basis.inner]
  simp only [overlap,History.mark,put,reverse,retime_cons,neg_zero,List.cons_append]
  exact h _

variable {I : Type} {G : Grid I} {f : Filter I} [f.NeBot] {l m : ℕ}
    (b : G.HasLimit f l S) (c : Tendsto G.beta f atTop)
    (u : ∀ᶠ k in f, Layer.Control (G.box k) (G.beta k) (l:ℤ) m m)

def spectators (G : Grid I) (w : Tape ℝ) (k : I) :=
  films (G.loops k) (retime (G.round k) w)

include b c u in
theorem reroute {r : I → ℕ}
    (edit : ∀ᶠ k in f, Average.Between (G.loops k i) (G.loops k j) (r k))
    (few : SmallCost G.beta f r) : A.M i = A.M j := by
  apply A.test_eq
  intro w
  have t := detour c u (A:=fun k => G.loops k i) (B:=fun k => G.loops k j)
    edit few (fun k => G.round k 0) (spectators G w)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((b.all ((0,i)::w)).sub (b.all ((0,j)::w))) t)

include b c u in
theorem rectangle_identity (x : ∀ k, Plane.Base (G.box k)) (r s : I → ℕ)
    (e : ∀ᶠ k in f, G.loops k i = Spatial.box (x k) (r k) (s k))
    (few : SmallCost G.beta f (fun k => r k * s k)) : A.M i = 1 := by
  apply A.test_one
  intro w
  have t := rectangle_motion c u x r s few (fun k => G.round k 0) (spectators G w)
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique_of_eventuallyEq ((b.all ((0,i)::w)).sub (b.all w)) t ?_
  filter_upwards [e] with k p
  change expectation _ _ (Layer.eval (insertion (G.loops k i) _ :: spectators G w k)) -
    G.thermal _ _ _ = _
  rw [p]
  rfl

include b c u in
theorem balanced_identity (h : ∀ᶠ k in f, (G.loops k i).balanced)
    (few : SmallCost G.beta f (fun k => (G.loops k i).word.length^2)) :
    A.M i = 1 := by
  apply A.test_one
  intro w
  have t := balanced_motion c u (A:=fun k => G.loops k i)
    h few (fun k => G.round k 0) (spectators G w)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((b.all ((0,i)::w)).sub (b.all w)) t)

end Model

#print axioms Model.test_eq
#print axioms Model.test_one
#print axioms Model.reroute
#print axioms Model.rectangle_identity
#print axioms Model.balanced_identity

end YMCS.Torus.WilsonLoop.Time
