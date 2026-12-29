import StripCutSew
/-! Exact sewing for the unpaired signed determinant at a finite polynomial degree. The test is any measurable function of one spatial slice in the unit interval. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

variable {g β : ℝ} {k : ℤ} {A B : ℕ} {α w : ℕ → ℝ} {G : Period → ℝ}

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {N : Shape} {I J : Type} [Fintype I] [Fintype J]

def onField (e : (N 2).val = span2 m n + 1) (u : Mask (Links N)) : Mask (Field N) :=
  (two (Line N) u m n).pull (p := fun U => openAt (slices e U))
    ((show Measurable (fun a : Ribbon N (span2 m n) => openAt a) by unfold openAt; fun_prop).comp
      (slices_cont e).measurable)

lemma positions (e : (N 2).val = span2 m n + 1) (u : Mask (Links N)) (U : Field N) :
    (onField e u).f U =
      u.f (links e U 0) * u.f (links e U ⟨n+2,by unfold span2; omega⟩) :=
  two_read u m n (openAt (slices e U))

def measuredCharge (β : ℝ) (j r : ℕ) (u : Mask (Field N)) :=
  ∫ U, u.f U • charge β j r U ∂prior N

set_option maxHeartbeats 600000 in
theorem slice_identity {p : 0 ≤ β} {F : AllMat (Row N) → WilsonSlice.Mat J}
    {h : Amplifies (fun z => z^r) F} [DecidableEq I]
    (e : (N 2).val = span2 m n + 1) (T : Gate (model p j h) I) (u : Mask (Links N)) :
    let P := T.value (sides N) (slice (Line N) u)
    let L := T.heat (sides N)
    trace (L^(m+1) * Pᴴ * L^(n+1) * P) = measuredCharge β j r (onField e u) := by
  dsimp only
  rw [← two_value,T.cyclic]
  have q : MeasurePreserving (grouping e) (prior N) (periodic (sides N) (upright N) (span2 m n)) :=
    split_law e
  rw [← q.integral_comp']
  refine integral_congr_ae (.of_forall fun U => ?_)
  change (onField e u).f U • (model p j h).walk (links e U) (line e U) = _
  rw [charged_identity e]

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
