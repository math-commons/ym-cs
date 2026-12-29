import StripCutWordBandEventL2Approx
/-! Every finite measurable partition gives a lower certificate. Together they recover the full squared density norm as a supremum. -/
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
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}

theorem Valid.from_codes (e : Valid ρ ν) (f : Mask X)
    (h : ∀ n, histogram ρ ν (code f n) ≤ c) :
    score ρ (ν.rnDeriv ρ) f.f ^ 2 ≤ spread ρ f.f * c := by
  letI := e.prob
  refine le_of_tendsto_of_tendsto
    ((score_limit (SignedMeasure.integrable_rnDeriv ν ρ) (coarse_limit f)).pow 2)
    ((spread_limit (ρ:=ρ) (coarse_limit f)).mul_const c) (.of_forall fun n => ?_)
  have l := h n
  rw [e.hist (code_meas _ _)] at l
  have q := (e.project (code_meas f n)).1.bound (decode n)
  rw [e.transfer (code_meas f n),spread_map _ (code_meas f n)] at q
  exact q.trans (mul_le_mul_of_nonneg_left l (spread_nn ρ _))

def AllBins (ρ : Measure X) (ν : SignedMeasure X) (c : ℝ) :=
  ∀ n, ∀ proj : X → Fin (n+2), Measurable proj → histogram ρ ν proj ≤ c

theorem Valid.partition (e : Valid ρ ν) (p : 0 ≤ c) :
    AllBins ρ ν c ↔ value ρ ν ≤ c := by
  constructor
  · intro h
    exact (e.iff p).mp fun f => e.from_codes f fun n => h n _ (code_meas f n)
  intro h n proj a
  rw [e.hist a]
  exact (e.project a).2.trans h

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
