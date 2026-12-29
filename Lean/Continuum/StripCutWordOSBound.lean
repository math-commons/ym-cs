import StripCutWordOSShift
/-! Each single spectral diagonal decreases. Triangle inequalities suffice to bound each orbit before proving contractivity. -/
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

lemma energy (x : Point A) : ‖ket x‖^2 = (A.data (x.time+x.time) x.label x.label).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ),inner_ket]
  rfl

lemma diagonal_law (A : Law) (i : ℕ) : ∃ ρ : FiniteMeasure ℝ,
    Laplace (ρ : Measure ℝ) (transform ρ) ∧
    ∀ t : ℝ, 0 < t → (A.data t i i).re = transform ρ t := by
  obtain ⟨ρ,h⟩ := A.spectral {i} (fun _ => 1)
  refine ⟨ρ,h.laplace,fun t p => ?_⟩
  simpa [form] using congrArg Complex.re (h.value t p)

lemma ket_bound (x : Point A) (s : ℝ≥0) : ‖shift s (ket x)‖ ≤ ‖ket x‖ := by
  obtain ⟨ρ,p,u⟩ := diagonal_law A x.label
  have a := add_pos x.pos x.pos
  have b := add_pos (move s x).pos (move s x).pos
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [shift_ket,energy,energy,u _ a,show (move s x).label = x.label from rfl,u _ b]
  refine integral_mono_ae (p.finite b.le) (p.finite a.le) ?_
  filter_upwards [p.positive] with t ht
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg (add_le_add
    (le_add_of_nonneg_right s.property) (le_add_of_nonneg_right s.property))) ht

lemma orbit_bound (f : Pre A) : ∃ C : ℝ, ∀ s : ℝ≥0, ‖shift s f‖ ≤ C := by
  induction f using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add f g hf hg =>
    obtain ⟨b,hb⟩ := hf
    obtain ⟨c,hc⟩ := hg
    refine ⟨b+c,fun s => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hb s) (hc s))
  | single x a =>
    refine ⟨‖a‖*‖ket x‖,fun s => ?_⟩
    rw [← Finsupp.smul_single_one x a,map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (ket_bound x s) (norm_nonneg _)

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
