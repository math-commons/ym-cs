import JetStationaryTrack
/-!
# The exact stationary covariance sum and its comparison with the signed field
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History k P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

namespace Trail
variable {t} {m : ℕ} (y : t.Trail m)
theorem stationary_sum (hm : m ≤ h.n+1) (empty : t.Empty) :
    y.reference m hm = ∑ i ∈ prefixSet (h.n+1) m, y.realSource i := by
  let f := fun i : ℕ => if q : i ≤ h.n+1 then y.reference i q else 0
  have b : f 0 = 0 := by
    have k : (t.frame 0).state.ψ = fun _ => 0 := empty
    dsimp only [f]
    rw [dif_pos (Nat.zero_le _),reference,bondAt,RealBond.value]
    change evenPart (t.frame 0).state.ψ _ = 0
    simp [k,evenPart]
  have e := telescope hm f
  rw [b,sub_zero,show f m = _ from dif_pos hm] at e
  rw [← e]
  refine sum_congr rfl fun i u => ?_
  dsimp only [f]
  rw [dif_pos (show i.val+1 ≤ h.n+1 from i.isLt),dif_pos i.isLt.le,y.reference_step i ((in_prefix i).mp u)]
  exact add_sub_cancel_left _ _

theorem reference_error (hm : m ≤ h.n+1) (empty : t.Empty) :
    ‖y.bond m - ∑ i ∈ prefixSet (h.n+1) m, y.realSource i‖ ≤
      2*r.oddBond z (t.frame m).scale := by
  rw [← y.stationary_sum hm empty]
  exact t.bond_error hm (y.pt m)

#print axioms stationary_sum
#print axioms reference_error
end Trail
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
