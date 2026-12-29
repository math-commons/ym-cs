import StripCutWordBandEventL2WilsonDispMoveRange
/-! One direction works simultaneously at every prescribed length in range. The base can still depend on length for a general finite measure. -/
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
namespace Spatial
open Rigid Rectangle
variable {β : ℝ} {A B : ℕ}

variable {μ₀ : Measure (Links N)} [IsFiniteMeasure μ₀] {E : Finset (Plane.Edge N)}

lemma damping_anti {S : Finset (Plane.Edge N)} (h : S ⊆ E) (r : ℕ) :
    damping μ₀ r E ≤ damping μ₀ r S := by
  have q (T : Finset (Plane.Edge N)) : Integrable (fun X => exp (-total r T X)) μ₀ :=
    integrable_test ⟨_,Real.continuous_exp.comp (total_cont r T).neg⟩
  apply integral_mono (q E) (q S)
  intro X
  exact Real.exp_le_exp.mpr (neg_le_neg
    (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => loss_nonneg (bank r X i))))

theorem universal_edge (r : ℕ) (p : E.Nonempty) :
    ∃ e ∈ E, ∀ d : ℕ, 2*d ≤ 3*r → ∃ x,
      damping μ₀ r E ≤ response (μ₀.map (stripLoop x e.2 d)) E.card := by
  letI := tilt_finite (μ₀:=μ₀) r E
  obtain ⟨e,b,q⟩ := pick_edge (μ₀:=tilted μ₀ r E) p r
  refine ⟨e,b,fun d h => ?_⟩
  obtain ⟨x,j⟩ := prescribe (μ₀:=tilted μ₀ r E) e h
  refine ⟨x,?_⟩
  rw [response,integral_map (strip_cont _ _ _).measurable.aemeasurable
    (profile_cont _).aestronglyMeasurable]
  apply tilt_compare r (fun X => (E.card:ℝ)*stripCost x e.2 d X/16)
    ((continuous_const.mul (continuous_const.sub (continuous_half.comp
      (strip_cont x e.2 d)))).div_const _)
  rw [integral_div,integral_const_mul]
  linarith only [q,mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℝ) E.card)]

end Spatial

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
