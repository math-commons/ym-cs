import LoopTimeChargeDiscarded
/-!
# Infinite contact multiplicity at every uniformly positive physical winding length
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

namespace Charge
open scoped NNReal InnerProductSpace
open Grid (Data)
open History
open Polynomial
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : Model S E)

variable {I : Type} {G : Grid I} {f : Filter I} {k : ℕ} {t : ℝ≥0}

variable {i m : ℕ}

open Transfer
variable [f.NeBot]
variable (h : G.HasLimit f k S) (a : Winds G f i) (v : Tendsto G.beta f atTop)
include h a v

variable {c : ℝ} (p : 0 < c) (e : ∀ᶠ j in f, c ≤ lengthOverBeta G j)
include p e

theorem lost_half :
    ∀ᶠ m : ℕ in atTop, 1/2 ≤ ‖discarded A (modeVector A i m)‖^2 := by
  have z := (projected_modes A h a v p e).norm.pow 2
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0)] at z
  filter_upwards [z.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with m r
  change ‖Transfer.project A.flow (modeVector A i m)‖^2 < 1/2 at r
  rw [discarded_norm]
  linarith [mode_floor A h a m]

theorem lost_overlaps (n : ℕ) :
    Tendsto (fun m => ⟪discarded A (modeVector A i n),discarded A (modeVector A i m)⟫_ℂ)
      atTop (𝓝 0) := by
  have z : Tendsto (fun m => ⟪Transfer.project A.flow (modeVector A i n),
      Transfer.project A.flow (modeVector A i m)⟫_ℂ) atTop
      (𝓝 ⟪Transfer.project A.flow (modeVector A i n),0⟫_ℂ) :=
    tendsto_const_nhds.inner (projected_modes A h a v p e)
  have y := (mode_overlaps A h a v p e n).sub z
  rw [inner_zero_right,sub_zero] at y
  exact y.congr fun m => (discarded_inner A _ _).symm

theorem infinite_contact : ¬FiniteDimensional ℂ (contact A.flow) :=
  compactness_obstruction (fun m => discarded A (modeVector A i m))
    (lost_half A h a v p e) (lost_overlaps A h a v p e)

end Charge

#print axioms Charge.lost_half
#print axioms Charge.lost_overlaps
#print axioms Charge.infinite_contact

end YMCS.Torus.WilsonLoop.Time
