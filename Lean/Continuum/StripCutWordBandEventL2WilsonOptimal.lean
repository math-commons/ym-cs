import StripCutWordBandEventL2WilsonApprox
/-! Information is exactly the supremum of the gains for any uniformly dense family of continuous real test functions. The family need not consist of centered functions. -/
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

variable [NormalSpace X] [ρ.WeaklyRegular] {ι : Type} {P : ι → C(X,ℝ)}

lemma near_attain (e : Valid ρ ν) (h : Near P) (p : 0 < ε) :
    ∃ i, value ρ ν - gain ρ ν (P i) ≤ ε := by
  have a : 0 < ε/4 := by positivity
  obtain ⟨f,y⟩ := continuous_error e a
  obtain ⟨i,b⟩ := h f (Real.sqrt (ε/4)) (Real.sqrt_pos.2 a)
  have q := near_error e f (P i) b
  rw [Real.sq_sqrt a.le] at q
  exact ⟨i, by linarith only [q,y]⟩

theorem all_tests (e : Valid ρ ν) (h : Near P) :
    value ρ ν ≤ c ↔ ∀ i, gain ρ ν (P i) ≤ c := by
  constructor
  · exact fun u i => (gain_le e _).trans u
  intro u
  by_contra! q
  obtain ⟨i,y⟩ := near_attain e h (show 0 < (value ρ ν-c)/2 by linarith)
  linarith only [y,u i,q]

theorem witness (e : Valid ρ ν) (h : Near P) :
    c < value ρ ν ↔ ∃ i, c < gain ρ ν (P i) := by
  simpa only [not_le,not_forall] using not_congr (all_tests (c:=c) e h)

theorem exact_sup (e : Valid ρ ν) (h : Near P) :
    IsLUB (Set.range fun i => gain ρ ν (P i)) (value ρ ν) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    exact gain_le e _
  · exact fun _ y => (all_tests e h).mpr fun i => y (Set.mem_range_self i)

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
