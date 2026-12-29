import TiltBranch
import TiltRootLog
import GibbsDensity
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

open Vertices Gibbs MeasureTheory
variable {ι J E α : Type} [NormedAddCommGroup E] [MeasurableSpace E]
  {V : Input ι α E ℂ} {P : Parameters} {v : α → ℂ}
  {N b : ℝ} {A : Conditioning.Cover ι J N} {z w : ℂ}
variable [Fintype ι] [LinearOrder ι]
open Finset
open Occurrence
variable [Countable α] [BorelSpace E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
open Conditioned

def signedBranch (V : Input ι α E ℂ) (r : Room P) (v : α → ℂ) :=
  let H := logSum μ (amplified V) r.more (spin V v)
  fun z => H z - slip H 0

/-- Holomorphic lift on the full tilt disk with a bound linear in the
number of high positions. The same physical cutoff is used throughout. -/
theorem disk (r : Room P) (t : Local V P v A b) (c : Coordinates V)
    (dim : Module.finrank ℝ E = 3) :
    LogDisk (product μ (P.δ/P.t)) (profile V P v) (signedBranch μ V r v) (3*Fintype.card ι) := by
  have p := div_pos (P.tp.trans_le P.td) P.tp
  letI := prob_cube ι μ p
  have win := cube (I := ι) μ p
  refine bind (H := logSum μ (amplified V) r.more (spin V v))
    win (profile_cont t c) ?_ (sum_diff μ r t dim) (fun z h => (reading μ r t dim h).1)
  intro z h
  rw [(reading μ r t dim h).2]
  apply integral_congr_ae
  filter_upwards [win.full] with x hx
  exact congrArg exp ((full_rotation r t z x).trans (congrArg (rotate z) (profile_value hx).symm))

omit [Countable α] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
lemma spin_real (r : Room P) (t : Local V P v A b) (w : ℝ) :
    Gibbs.exponent (amplified V) r.more (spin V v w) = along w (profile V P v) := by
  funext x
  rw [Gibbs.exponent,actualLog,full_rotation r t,rotate_real,ofReal_re]
  rfl

omit [Countable α] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem control (r : Room P) (t : Local V P v A b) (c : Coordinates V)
    (h : 0 ≤ b) (w : ℝ) (p : |w| ≤ 4) :
    ∃ H, Controlled A b (P.δ/P.t) (along w (profile V P v)) H := by
  have l := spinning (z := w) r t (by simpa using p.trans (show (4:ℝ) ≤ 5 by norm_num))
  rw [← spin_real r t]
  exact ⟨_,l.controlled h ⟨c.1,c.2⟩⟩

end TiltDisk
end YMCS.SignedCover
end
