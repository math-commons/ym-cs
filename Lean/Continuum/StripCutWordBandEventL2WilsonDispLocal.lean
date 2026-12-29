import StripCutWordBandEventL2WilsonDispPairCost
import StripCutWordBandEventL2WilsonDispMarkov
/-! One deterministic edge and two long opposite staples inherit the integrated deficit on any event of bounded total loss. -/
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

lemma edge_int (r : ℕ) (e : Plane.Edge N) : Integrable (cost r e) μ₀ :=
  integrable_test ⟨_,cost_cont r e⟩

lemma total_int (r : ℕ) (E : Finset (Plane.Edge N)) : Integrable (total r E) μ₀ :=
  integrable_test ⟨_,total_cont r E⟩

theorem pick_edge (u : E.Nonempty) (r : ℕ) :
    ∃ e ∈ E, (E.card : ℝ) * (∫ X, cost r e X ∂μ₀) ≤ ∫ X, total r E X ∂μ₀ := by
  unfold total
  rw [integral_finsetSum _ fun e _ => edge_int r e]
  exact pick_low u _

theorem pick_opposite (u : E.Nonempty) (r : ℕ) :
    ∃ e ∈ E, ∃ i j : Fin (r+1), r ≤ 2*i.val ∧ r ≤ 2*j.val ∧
    (E.card : ℝ) * (∫ X, deficit r e (i,true) (j,false) X ∂μ₀) ≤
      16 * ∫ X, total r E X ∂μ₀ := by
  obtain ⟨e,h,b⟩ := pick_edge (μ₀:=μ₀) u r
  obtain ⟨i,j,a,v,q⟩ := choose_pair (μ₀:=μ₀) r e
  refine ⟨e,h,i,j,a,v,?_⟩
  linarith only [b,mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) E.card)]

lemma restrict_cost (r : ℕ) (E : Finset (Plane.Edge N)) (M : ℝ) :
    (∫ X in below r E M, total r E X ∂μ₀) ≤ M * μ₀.real (below r E M) := by
  have u := integral_mono_ae (total_int (μ₀:=μ₀.restrict (below r E M)) r E)
    (integrable_const M) (show ∀ᵐ X ∂μ₀.restrict (below r E M), total r E X ≤ M from
      ae_restrict_mem (below_meas _ _ _))
  rwa [setIntegral_const,smul_eq_mul,mul_comm] at u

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
