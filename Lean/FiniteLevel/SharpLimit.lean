import SharpCost
/-!
# Shrinking and rerouting spatial contours at the improved area scale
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
variable {I : Type} {W : I → Shape} {b : I → ℝ} {f : Filter I} {n : I → ℕ}

variable {A B : ∀ j, Spatial (W j)}
variable (g : Tendsto b f atTop) (z : ∀ᶠ j in f, EvenBox (W j)) (v : Room W b f)

include g z v in
theorem reroute (p : ∀ᶠ j in f, Between (A j) (B j) (n j)) (a : Small b f n)
    (t : ∀ j, Stamp (W j)) (L : ∀ j, List (Layer (W j) 2)) :
    Tendsto (fun j =>
      expectation (b j) k (Layer.eval (insertion (A j) (t j)::L j)) -
      expectation (b j) k (Layer.eval (insertion (B j) (t j)::L j))) f (𝓝 0) := by
  refine small g z v k a _ ?_
  filter_upwards [p] with j e D p' o b' f' using estimate o p' b' f' (t j) (L j) e

include g z v in
theorem squares (x : ∀ j, Plane.Base (W j)) (w y : I → ℕ)
    (a : Small b f (fun j => w j * y j))
    (t : ∀ j, Stamp (W j)) (L : ∀ j, List (Layer (W j) 2)) :
    Tendsto (fun j =>
      expectation (b j) k (Layer.eval (insertion (Spatial.box (x j) (w j) (y j)) (t j)::L j)) -
      expectation (b j) k (Layer.eval (L j))) f (𝓝 0) := by
  refine small g z v k a _ ?_
  exact Eventually.of_forall fun j D p' o b' f' => rectangle o p' b' f' (t j) (L j) (x j) (w j) (y j)

include g z v in
theorem shrink (p : ∀ᶠ j in f, (A j).balanced)
    (a : Small b f (fun j => (A j).word.length^2))
    (t : ∀ j, Stamp (W j)) (L : ∀ j, List (Layer (W j) 2)) :
    Tendsto (fun j => expectation (b j) k (Layer.eval (insertion (A j) (t j)::L j)) -
      expectation (b j) k (Layer.eval (L j))) f (𝓝 0) := by
  refine small g z v k a _ ?_
  filter_upwards [p] with j e D p' o b' f' using balanced o p' b' f' (t j) (L j) e

#print axioms reroute
#print axioms squares
#print axioms shrink


end Sharp
end Detour

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
