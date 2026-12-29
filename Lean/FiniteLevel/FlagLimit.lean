import FlagCost
/-!
# Unrestricted detour stability for arbitrary boxes, contours, levels and spectator layers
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

variable {I : Type} {W : I → Shape} {b : I → ℝ} {f : Filter I} {n : I → ℕ}

variable {A B : ∀ j, Spatial (W j)}
variable (c : Tendsto b f atTop) (z : ∀ᶠ j in f, EvenBox (W j))

include c z in
theorem reroute (p : ∀ᶠ j in f, Between (A j) (B j) (n j)) (a : SmallCost b f n)
    (t : ∀ j, Stamp (W j)) (L : ∀ j, List (Layer (W j) 2)) :
    Tendsto (fun j =>
      expectation (b j) k (Layer.eval (insertion (A j) (t j)::L j)) -
      expectation (b j) k (Layer.eval (insertion (B j) (t j)::L j))) f (𝓝 0) := by
  refine small c z k a _ ?_
  filter_upwards [p] with j e h u using estimate h u (t j) (L j) e

include c z in
theorem squares (x : ∀ j, Plane.Base (W j)) (w y : I → ℕ)
    (a : SmallCost b f (fun j => w j * y j))
    (t : ∀ j, Stamp (W j)) (L : ∀ j, List (Layer (W j) 2)) :
    Tendsto (fun j =>
      expectation (b j) k (Layer.eval (insertion (Spatial.box (x j) (w j) (y j)) (t j)::L j)) -
      expectation (b j) k (Layer.eval (L j))) f (𝓝 0) := by
  refine small c z k a _ ?_
  exact Eventually.of_forall fun j h u => rectangle h u (t j) (L j) (x j) (w j) (y j)

include c z in
theorem shrink (p : ∀ᶠ j in f, (A j).balanced)
    (a : SmallCost b f (fun j => (A j).word.length^2))
    (t : ∀ j, Stamp (W j)) (L : ∀ j, List (Layer (W j) 2)) :
    Tendsto (fun j => expectation (b j) k (Layer.eval (insertion (A j) (t j)::L j)) -
      expectation (b j) k (Layer.eval (L j))) f (𝓝 0) := by
  refine small c z k a _ ?_
  filter_upwards [p] with j e h u using balanced h u (t j) (L j) e

#print axioms reroute
#print axioms squares
#print axioms shrink

end Detour

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
