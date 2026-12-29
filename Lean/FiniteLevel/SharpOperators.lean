import SharpLimit
/-!
# Path equality in the full operator model at the improved area scale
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
variable {I : Type} {G : Time.Grid I} {f : Filter I} [f.NeBot] {l : ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {S : Time.Grid.Data} (A : Time.Model S E) {i j : ℕ}
variable (b : G.HasLimit f l S) (g : Tendsto G.beta f atTop) (v : Room G.box G.beta f)

include b g v in
theorem operator_eq {r : I → ℕ}
    (edit : ∀ᶠ k in f, Average.Between (G.loops k i) (G.loops k j) (r k))
    (few : Small G.beta f r) : A.M i = A.M j := by
  apply A.test_eq
  intro w
  have t := Sharp.reroute (k:=l) g b.grows.even v (A:=fun k => G.loops k i) (B:=fun k => G.loops k j)
    edit few (fun k => G.round k 0) (Model.spectators G w)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((b.all ((0,i)::w)).sub (b.all ((0,j)::w))) t)

include b g v in
theorem rectangle_identity (x : ∀ k, Plane.Base (G.box k)) (r s : I → ℕ)
    (e : ∀ᶠ k in f, G.loops k i = Spatial.box (x k) (r k) (s k))
    (few : Small G.beta f (fun k => r k * s k)) : A.M i = 1 := by
  apply A.test_one
  intro w
  have t := squares (k:=l) g b.grows.even v x r s few (fun k => G.round k 0) (Model.spectators G w)
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique_of_eventuallyEq ((b.all ((0,i)::w)).sub (b.all w)) t ?_
  filter_upwards [e] with k p
  change expectation _ _ (Layer.eval (insertion (G.loops k i) _ :: Model.spectators G w k)) -
    G.thermal _ _ _ = _
  rw [p]
  rfl

include b g v in
theorem balanced_identity (h : ∀ᶠ k in f, (G.loops k i).balanced)
    (few : Small G.beta f (fun k => (G.loops k i).word.length^2)) :
    A.M i = 1 := by
  apply A.test_one
  intro w
  have t := shrink (k:=l) g b.grows.even v (A:=fun k => G.loops k i)
    h few (fun k => G.round k 0) (Model.spectators G w)
  exact sub_eq_zero.mp (tendsto_nhds_unique ((b.all ((0,i)::w)).sub (b.all w)) t)

#print axioms operator_eq
#print axioms rectangle_identity
#print axioms balanced_identity


end Sharp
end Detour

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
