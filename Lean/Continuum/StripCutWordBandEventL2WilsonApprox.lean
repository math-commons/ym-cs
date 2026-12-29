import StripCutWordBandEventL2WilsonGain
/-! Continuous functions approximate the signed density in squared error. A second, uniform approximation can use any prescribed dense family. -/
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
variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] in
lemma density_lp (e : Valid ρ ν) : MemLp (ν.rnDeriv ρ) 2 ρ :=
  (memLp_two_iff_integrable_sq
    (SignedMeasure.measurable_rnDeriv ν ρ).aestronglyMeasurable).mpr e.finite

lemma difference_int (e : Valid ρ ν) (f : C(X,ℝ)) :
    Integrable (fun x => (ν.rnDeriv ρ x-f x)^2) ρ := by
  letI := e.prob
  have l := (memLp_two_iff_integrable_sq f.continuous.aestronglyMeasurable).mpr
    (square_int (ρ:=ρ) f)
  exact ((density_lp e).sub l).integrable_sq

omit [CompactSpace X] in
lemma continuous_error [NormalSpace X] [ρ.WeaklyRegular] (e : Valid ρ ν) (p : 0 < ε) :
    ∃ f : C(X,ℝ), (∫ x, (ν.rnDeriv ρ x-f x)^2 ∂ρ) ≤ ε := by
  have h : MemLp (ν.rnDeriv ρ) (ENNReal.ofReal 2) ρ := by simpa using density_lp e
  obtain ⟨f,b,_⟩ := MemLp.exists_boundedContinuous_integral_rpow_sub_le
    (by norm_num : (0:ℝ) < 2) h p
  refine ⟨⟨f,f.continuous⟩,?_⟩
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs] at b
  exact b

def Near {ι : Type} (P : ι → C(X,ℝ)) :=
  ∀ f : C(X,ℝ), ∀ δ : ℝ, 0 < δ → ∃ i, ‖P i-f‖ < δ

lemma near_error (e : Valid ρ ν) (f p : C(X,ℝ)) (h : ‖p-f‖ < δ) :
    value ρ ν - gain ρ ν p ≤ 2*(∫ x, (ν.rnDeriv ρ x-f x)^2 ∂ρ)+2*δ^2 := by
  letI := e.prob
  rw [square_error e]
  have q := (difference_int e f).const_mul (2:ℝ)
  have a := integrable_const (μ:=ρ) (2*δ^2)
  have b := integral_mono (difference_int e p) (q.add a) (fun x => by
    have u : |p x-f x| ≤ δ := by
      rw [← Real.norm_eq_abs]
      exact ((p-f).norm_coe_le_norm x).trans h.le
    change (ν.rnDeriv ρ x-p x)^2 ≤ 2*(ν.rnDeriv ρ x-f x)^2+2*δ^2
    nlinarith only [sq_le_sq.mpr (u.trans (le_abs_self _)),
      sq_nonneg (ν.rnDeriv ρ x-f x+(p x-f x))])
  simp only [Pi.add_apply] at b
  rw [integral_add q a,integral_const_mul,integral_const,probReal_univ,one_smul] at b
  exact b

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
