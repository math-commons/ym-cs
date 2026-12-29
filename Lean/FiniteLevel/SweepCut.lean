import SweepKernel
/-!
# Complementary sets of links and complementary spin updates on the Wilson cut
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

namespace Sweep
variable [TopologicalSpace J] [DiscreteTopology J] [MeasurableSpace J] [BorelSpace J]
open Jump Jump.Exchange
variable [Nonempty J] (S : Set (Plane.Edge (spatial n m j))) (b : Bool)
def budget (w : Cut n m j J → ℝ) (r : ℝ) (t : ℕ) :=
  cost (side S b) (side Sᶜ (!b)) (columns n m j h) (indexLaw n m j J) w r t

theorem variance {w : Cut n m j J → ℝ} (cw : Continuous w) (p : ∀ x, 0 < w x)
    (r : ℝ) (t : ℕ) :
    (columns n m j h).variation (indexLaw n m j J) w ≤ budget n m j h S b w r t := by
  apply variation _ _ (side_law S b) (side_law Sᶜ (!b)) (complementary S b) _ cw p live
  simpa only [compl_compl,Bool.not_not] using complementary (J:=J) Sᶜ (!b)

theorem comparison {w : Cut n m j J → ℝ} (cw : Continuous w) (p : ∀ x, 0 < w x)
    (r : ℝ) (t : ℕ) :
    CapSignal.part (regularGrid m) l n 1 j ^ 2 - CapSignal.part (regularGrid m) l n 2 j ≤
      budget n m j h S b w r t := by
  rw [← columns_mass n m j h,← columns_square n m j h]
  exact ((columns n m j h).variation_bound (columns_symm n m j h) cw p).trans
    (variance n m j h S b cw p r t)

end Sweep

#print axioms Sweep.variance
#print axioms Sweep.comparison

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
