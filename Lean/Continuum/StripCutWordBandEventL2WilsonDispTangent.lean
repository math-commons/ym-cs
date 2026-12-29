import StripCutWordBandEventL2WilsonDispTilt
/-! The tangent inequality under a weighted finite law gives a log-free comparison between average attenuation and a test on one selected pair. -/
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
namespace Dispersion
variable {J I : Type} [Fintype J]
variable {μ₀ : Measure (Links N)} {ν₀ : SignedMeasure (Links N)}
variable [IsFiniteMeasure μ₀] {E : Finset (Plane.Edge N)}

theorem tilt_compare (r : ℕ) (f : Links N → ℝ) (m : Continuous f)
    (h : (∫ X, f X ∂tilted μ₀ r E) ≤ ∫ X, total r E X ∂tilted μ₀ r E) :
    damping μ₀ r E ≤ ∫ X, exp (-f X) ∂μ₀ := by
  rw [tilt_integral,tilt_integral] at h
  have t := Real.continuous_exp.comp (total_cont r E).neg
  have a : Integrable (fun X => exp (-total r E X)) μ₀ := integrable_test ⟨_,t⟩
  have b : Integrable (fun X => exp (-total r E X) * total r E X) μ₀ :=
    integrable_test ⟨_,t.mul (total_cont r E)⟩
  have c : Integrable (fun X => exp (-total r E X) * f X) μ₀ := integrable_test ⟨_,t.mul m⟩
  have d : Integrable (fun X => exp (-f X)) μ₀ := integrable_test ⟨_,Real.continuous_exp.comp m.neg⟩
  have u := integral_mono ((a.add b).sub c) d (fun X => tangent _ _)
  simp only [Pi.sub_apply,Pi.add_apply] at u
  have j : Integrable (fun X => exp (-total r E X)+exp (-total r E X)*total r E X) μ₀ :=
    a.add b
  rw [integral_sub j c,integral_add a b] at u
  unfold damping
  linarith only [h,u]

theorem pair_exponential (r : ℕ) (u : E.Nonempty) :
    ∃ e ∈ E, ∃ i j : Fin (r+1), r ≤ 2*i.val ∧ r ≤ 2*j.val ∧
    damping μ₀ r E ≤ ∫ X, exp (-((E.card:ℝ)*deficit r e (i,true) (j,false) X/16)) ∂μ₀ := by
  letI := tilt_finite (μ₀:=μ₀) r E
  obtain ⟨e,q,i,j,a,b,h⟩ := pick_opposite (μ₀:=tilted μ₀ r E) u r
  refine ⟨e,q,i,j,a,b,tilt_compare r (fun X => (E.card:ℝ)*deficit r e (i,true) (j,false) X/16) ?_ ?_⟩
  · exact (continuous_const.mul (deficit_cont _ _ _ _)).div_const _
  rw [integral_div,integral_const_mul]
  linarith only [h]

end Dispersion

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
