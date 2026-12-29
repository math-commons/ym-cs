import BathGrid
/-!
# A weighted Dirichlet and residual test directly on the continuous Wilson half slab
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open Plane CapSignal SiteCut.MomentCap
variable (n m j : ℕ)

variable [DecidableEq J] {l : ℕ} {F : AllMat (Row (spatial n m j)) → Mat J}
  (h : Amplifies (fun z => z^l) F)

variable [TopologicalSpace J] [DiscreteTopology J] [MeasurableSpace J] [BorelSpace J]
open Jump Jump.Exchange
variable [Nonempty J] {I : Type} [Fintype I] [TopologicalSpace I]
  [DiscreteTopology I] [MeasurableSpace I] [BorelSpace I]
  (S : I → Set (Plane.Edge (spatial n m j))) (spin : I → Bool)

abbrev Cut (n m j : ℕ) (J : Type) := Links (spatial n m j) × J

def work (w : Cut n m j J → ℝ) (cw : Continuous w) (p : ∀ x, 0 < w x)
    (γ : ℝ) (G : Cut n m j J × Cut n m j J → Cut n m j J → ℂ) :=
  let μ := indexLaw n m j J
  (refreshBlocks S spin cw p).cost (columns n m j h) μ μ
    (draws (spatial n m j) J I) w γ G

theorem on_cut {w : Cut n m j J → ℝ} (cw : Continuous w) (p : ∀ x, 0 < w x)
    {γ : ℝ} (hγ : 0 < γ)
    {G : Cut n m j J × Cut n m j J → Cut n m j J → ℂ}
    (cg : Continuous (Function.uncurry G)) :
    (columns n m j h).variation (indexLaw n m j J) w ≤
      work n m j h S spin w cw p γ G :=
  (refreshBlocks S spin cw p).cost_bound (columns n m j h)
    (reversible S spin cw p) cw p hγ cg

theorem cut_comparison {w : Cut n m j J → ℝ} (cw : Continuous w) (p : ∀ x, 0 < w x)
    {γ : ℝ} (hγ : 0 < γ)
    {G : Cut n m j J × Cut n m j J → Cut n m j J → ℂ}
    (cg : Continuous (Function.uncurry G)) :
    CapSignal.part (regularGrid m) l n 1 j ^ 2 - CapSignal.part (regularGrid m) l n 2 j ≤
      work n m j h S spin w cw p γ G := by
  rw [← columns_mass n m j h,← columns_square n m j h]
  exact ((columns n m j h).variation_bound (columns_symm n m j h) cw p).trans
    (on_cut n m j h S spin cw p hγ cg)

#print axioms on_cut
#print axioms cut_comparison

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
