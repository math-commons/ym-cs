import StripCutWordBandEventL2Optimal
/-! Exact least upper bound of all variance-normalized squared responses. Zero is explicitly included to cover a trivial probability space. -/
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

def value (ρ : Measure X) (ν : SignedMeasure X) := information ρ (ν.rnDeriv ρ)

structure Valid (ρ : Measure X) (ν : SignedMeasure X) : Prop where
  prob : IsProbabilityMeasure ρ
  density : ρ.withDensityᵥ (ν.rnDeriv ρ) = ν
  zero : (∫ x, ν.rnDeriv ρ x ∂ρ) = 0
  finite : Integrable (fun x => ν.rnDeriv ρ x ^ 2) ρ

def ratios (ρ : Measure X) (w : X → ℝ) : Set ℝ :=
  insert 0 {x | ∃ f : Mask X, 0 < spread ρ f.f ∧ x = score ρ w f.f ^ 2 / spread ρ f.f}

lemma Valid.bound (e : Valid ρ ν) :
    Controls ρ (ν.rnDeriv ρ) (value ρ ν) := by
  letI := e.prob
  exact best (SignedMeasure.integrable_rnDeriv _ _) e.zero e.finite

lemma Valid.iff (e : Valid ρ ν) (p : 0 ≤ c) :
    Controls ρ (ν.rnDeriv ρ) c ↔ value ρ ν ≤ c := by
  letI := e.prob
  exact optimal (SignedMeasure.integrable_rnDeriv _ _)
    (SignedMeasure.measurable_rnDeriv _ _) e.zero e.finite p

theorem Valid.supremum (e : Valid ρ ν) :
    IsLUB (ratios ρ (ν.rnDeriv ρ)) (value ρ ν) := by
  letI := e.prob
  constructor
  · rintro x (rfl|⟨f,h,rfl⟩)
    · exact information_nn _ _
    rw [div_le_iff₀ h,mul_comm]
    exact e.bound f
  intro b l
  apply (e.iff (l (Set.mem_insert _ _))).mp
  intro f
  rcases (spread_nn ρ f).eq_or_lt with a|a
  · have y := e.bound f
    rwa [← a,zero_mul] at y ⊢
  rw [mul_comm,← div_le_iff₀ a]
  exact l (Or.inr ⟨f,a,rfl⟩)

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
