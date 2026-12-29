import StripCutWordOSBound
/-! A bounded orbit with the doubling inequality cannot exceed its initial value. In particular the time shifts preserve the null space. -/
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
variable {A : Law}

lemma doubling (w : ℝ≥0 → ℝ) (p : ∀ s, 0 ≤ w s)
    (u : ∃ C, ∀ s, w s ≤ C) (h : ∀ s, (w s)^2 ≤ w 0 * w (s+s)) (s : ℝ≥0) :
    w s ≤ w 0 := by
  let M := ⨆ t, w t
  have e : BddAbove (Set.range w) := by
    obtain ⟨C,hc⟩ := u
    exact ⟨C,by rintro _ ⟨i,rfl⟩; exact hc i⟩
  have l : ∀ t, w t ≤ M := le_ciSup e
  have q : 0 ≤ M := (p 0).trans (l 0)
  have b : M ≤ √(w 0 * M) := ciSup_le fun t =>
    le_sqrt_of_sq_le ((h t).trans (mul_le_mul_of_nonneg_left (l _) (p _)))
  have k : M^2 ≤ w 0 * M :=
    (pow_le_pow_left₀ q b 2).trans_eq (sq_sqrt (mul_nonneg (p _) q))
  apply (l s).trans
  by_contra! bad
  nlinarith only [k,mul_pos (sub_pos.mpr bad) ((p 0).trans_lt bad)]

theorem contraction (s : ℝ≥0) (f : Pre A) : ‖shift s f‖ ≤ ‖f‖ := by
  have h : ∀ t, ‖shift t f‖^2 ≤ ‖shift 0 f‖ * ‖shift (t+t) f‖ := by
    intro t
    rw [shift_zero,← inner_self_eq_norm_sq (𝕜 := ℂ),shift_symmetric,← shift_add]
    exact re_inner_le_norm _ _
  simpa only [shift_zero] using
    doubling (fun s => ‖shift s f‖) (fun _ => norm_nonneg _) (orbit_bound f) h s

def boundedShift (s : ℝ≥0) : Pre A →L[ℂ] Pre A :=
  (shift s).mkContinuous 1 fun f => by rw [one_mul]; exact contraction s f

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
