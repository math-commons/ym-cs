import ParityFourthNormalize
/-!
# Two explicit Gaussian integrals and their normalizing terms at every low background
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical YMCS.AbsoluteSeries
namespace YMCS.Curvature.Jet.Response
open Vertices CountableRows Occurrence Marked.Rows TagMoment TagStep
open AbsoluteSeries Evaluation Torus Torus.Vacuum
open Torus.WilsonLoop.Marked.High (Taylor sample has_mode sample_product sample_atom)
open Torus.WilsonLoop.Marked
variable {ι α : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (tag : α → Option (Fin 2)) (v : α → ℂ)
variable (s : Spare P) (row : Row V (twice P s))
    (hv : ∀ a, ‖v a‖ ≤ 1) (j : Fin 2 ↪ ι) (hit : Support V j tag)


include row hit in
theorem background_six {J : Type} (a : α → J →₀ ℕ) (u : J → ℂ)
    (hu : ∀ j, ‖u j‖ ≤ 1) (paid : ∀ i, ‖TaylorLog.decorate a u v i‖ ≤ 1) :
    pairLow V P j tag v s a 6 u =
      backgroundTwo V P tag (TaylorLog.decorate a u v) s +
      backgroundFour V P tag (TaylorLog.decorate a u v) s := by
  let w := TaylorLog.decorate a u v
  let c := selection V P j tag w s volume
  have key : pairLow V P j tag v s a 6 u = prefixAt (highOrder V) c 6 := by
    apply tsum_congr
    intro m
    rw [show c m = _ from decorated V P j tag v s a u hu m]
  have b := actual_pair V P j tag w s volume Slice.triple_dim row paid hit
  have r := bands (highOrder V) c (show Even 2 by decide) b.summable
    (marked_order V P tag w s row j)
  refine key.trans (r.2.2.1.trans (congrArg₂ (· + ·) ?_ ?_))
  · exact (pair_shell V P tag w s row paid j hit 2).symm.trans
      (order_pair_two V P tag w s row paid j hit)
  exact (pair_shell V P tag w s row paid j hit 4).symm.trans
    (order_pair_four V P tag w s row paid j hit)

#print axioms background_six
end YMCS.Curvature.Jet.Response
end
