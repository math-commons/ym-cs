import StripCutWordBandSandwich
/-! A strictly positive lower bound on the signed, damped first moment is necessary and sufficient for a nonzero excited subspace. The converse uses the unit and the full invariant projection. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {C₀ : ℕ → Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ}

def PositiveFirst (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (κ : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop,
    First (Torus.beta g (α (ψ t))) k (U i (φ a) (ψ t))
      (ticksAt α R (L (φ a)-2*H i-4) (ψ t)-1)
      (ticksAt α R 1 (ψ t)-1) (ticksAt α R 1 (ψ t)) κ

lemma Survey.fsum (v : Survey g k U H₀ ψ φ A ι)
    (p : ∀ i, 0 < α i) (q : 0 < g)
    (h : PositiveFirst g k U H₀ ψ φ i κ) :
    4*κ ≤ ‖center (origin A (ι i))‖^2 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 4)) (sharp_step A _)
  norm_num [Mixed.step]
  refine ((v.read i 3 0 rfl (by norm_num : (1:ℝ)+(0:ℕ)=1)).sub
    (v.read i 2 1 rfl (by norm_num : (1:ℝ)+(1:ℕ)=2))).lower ?_
  filter_upwards [h] with x u
  filter_upwards [u] with t d
  have j : 0 ≤ Torus.beta g (α (ψ t)) := (div_pos (by norm_num) (mul_pos (p _) q)).le
  exact drop_of_first j d

lemma Survey.first (v : Survey g k U H₀ ψ φ A ι)
    (p : ∀ i, 0 < α i) (q : 0 < g) (h : 0 < step A.data (ι i) 1) :
    ∃ κ > 0, PositiveFirst g k U H₀ ψ φ i κ := by
  norm_num [Mixed.step] at h
  have a := ((v.read i 2 1 rfl (by norm_num : (1:ℝ)+(1:ℕ)=2)).sub
    (v.read i 1 2 rfl (by norm_num : (1:ℝ)+(2:ℕ)=3)))
  obtain ⟨_,y,t⟩ := a
  refine ⟨_,half_pos (sub_pos.mpr h),?_⟩
  filter_upwards [t,y.eventually (lt_mem_nhds (half_lt_self (sub_pos.mpr h)))] with x u e
  filter_upwards [u.eventually (lt_mem_nhds e)] with s d
  have j : 0 ≤ Torus.beta g (α (ψ s)) := (div_pos (by norm_num) (mul_pos (p _) q)).le
  exact first_of_drop j d

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
