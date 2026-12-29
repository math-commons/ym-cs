import StripCutWordBandEventL2WilsonHankel
/-! A single power of the Wilson trace yields a quantitative detection bound even when the comparison changes with the cutoff. -/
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
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
variable {μ₀ : Measure (Links N)} {ν₀ : SignedMeasure (Links N)}

def ramp (L : C(Links N,SU)) : Mask (Links N) where
  f u := (1 + halfTrace (L u)) / 2
  meas := ((continuous_const.add (continuous_half.comp L.continuous)).div_const _).measurable
  pos u := by linarith only [(abs_le.mp (half_bounds (L u))).1]
  hi u := by linarith only [(abs_le.mp (half_bounds (L u))).2]

lemma first_trace (e : Valid μ₀ ν₀) (L : C(Links N,SU)) :
    moment (traceTest L) μ₀ ν₀ 1 = 2 * score μ₀ (ν₀.rnDeriv μ₀) (ramp L).f := by
  have h : (traceTest L 1 : Links N → ℝ) = fun u => 2*(ramp L).f u + (-1) := by
    funext u
    rw [trace_eval]
    dsimp only [ramp]
    ring
  rw [moment,h,affine_score (SignedMeasure.integrable_rnDeriv _ _) e.zero]

lemma first_gram (e : Valid μ₀ ν₀) (L : C(Links N,SU)) :
    gram (traceTest L) μ₀ 1 1 ≤ 1 := by
  letI := e.prob
  have z (u : Links N) : traceTest L 1 u ^ 2 ≤ 1 := by
    rw [trace_eval,pow_one]
    simpa using sq_le_sq.mpr (show |halfTrace (L u)| ≤ |(1:ℝ)| by simpa using half_bounds (L u))
  have q := integral_mono (square_int (ρ:=μ₀) (traceTest L 1)) (integrable_const (1:ℝ)) z
  simpa only [gram,sq,integral_const,probReal_univ,one_smul] using q

theorem linear_lower (e : Valid μ₀ ν₀) (L : C(Links N,SU)) (p : 0 ≤ c)
    (h : c ≤ score μ₀ (ν₀.rnDeriv μ₀) (ramp L).f) :
    4*c^2 ≤ table (traceTest L) μ₀ ν₀ {1} (fun _ => 2*c) := by
  simp only [table,quadraticForm,sum_singleton,first_trace e]
  linarith only [mul_le_mul_of_nonneg_left h p,
    mul_le_mul_of_nonneg_left (first_gram e L) (sq_nonneg c)]

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
