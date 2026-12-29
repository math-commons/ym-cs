import StripCutWordOSSharp
/-! A uniform signed drop at times one and two lower-bounds the squared norm of a specific vector orthogonal to every invariant state. -/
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
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}
variable {U : Families α R L d}

variable {D : ℕ → ℕ → ℕ} {H : ℕ → ℝ} {W₁ : ∀ j, Families α R L (D j)}


variable {A : Law} {m : ℝ}
variable {C₀ : ℕ → Law} {X₀ : ListWords α R L D}

variable {U₀ : ListWords α R L D}

theorem Unified.lower (v : Unified g k U₀ H μ ψ φ C₀ A)
    (l : Tendsto L atTop atTop) {i n : ℕ} (u : i ≤ n)
    (e : ∀ᶠ a in atTop, ∀ᶠ r in atTop,
      δ ≤ Words.reading g k (window U₀ n) (height H n) i 0 (φ a) (ψ r)) :
    4*δ ≤ ‖center (origin A i)‖^2 := by
  obtain ⟨Z,_,w,_⟩ := v.windows n
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 4)) (sharp_step A i)
  have y : step A.data i 0 = step (C₀ n).data i 0 := by
    rw [Mixed.step,Mixed.step,v.entry n i i u u _ (by positivity),
      v.entry n i i u u _ (by positivity)]
  rw [y]
  refine ge_of_tendsto (w.unit_outer i 0) ?_
  filter_upwards [e,(l.comp v.volume.tendsto_atTop).eventually
    (eventually_gt_atTop (2+2*height H n))] with a q b
  have h : (((0+1:ℕ):ℝ)+1) < L (φ a)-2*height H n := by
    push_cast
    rw [Function.comp_apply] at b
    linarith only [b]
  exact ge_of_tendsto (w.unit_inner i 0 (φ a) h) q

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
