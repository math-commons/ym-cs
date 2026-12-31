import JetPhaseLimit
/-!
# Reading the infinitesimal phase from measurements on the unit box
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type} (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (v : α → ℂ) (X : ι → Colour.Triple)

open Filter
open scoped Topology

def trial (F : (ι → Colour.Triple) → ℝ) (X : ι → Colour.Triple) (r : ℝ) :=
  (F (r • X) + F (-(r • X)))/2 / r^2

variable [LinearOrder ι] {S : Finset ι} (h : pulse S X)
    (hv : ∀ a, ‖v a‖ ≤ 1) (row : Row V P) (u : linearCoords V)

include h hv row u in
theorem observable (F : (ι → Colour.Triple) → ℝ)
    (ok : ∀ Y, pulse S Y → F Y = (bulk V P v Y).im) :
    Tendsto (trial F X) (𝓝[≠] 0) (𝓝 (quadratic V P v X).im) := by
  refine read_exact V P v X h hv row u (fun r : ℝ => (F (r • X) + F (-(r • X)))/2) ?_
  intro r hr
  dsimp only
  rw [← neg_smul,ok _ (small_pulse X h hr),ok _
    (small_pulse X h (by simpa using hr : |-r| ≤ 1))]

#print axioms observable
end YMCS.Curvature.Jet.Sparse
end
