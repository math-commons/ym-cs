import StripCutWordBandForward
/-! The positive contribution alone is an exact nontriviality criterion, uniform over all word frames. -/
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

theorem positive_iff (d : Original g k U H₀ ψ φ A)
    (p : ∀ i, 0 < α i) (z : Tendsto α atTop (𝓝[>] 0)) (q : 0 < g)
    (a : 0 < R) (l : Tendsto L atTop atTop) (w : ∀ i, Width α R (D i) (H₀ i)) :
    Excited A ↔ ∃ i κ, 0 < κ ∧ Forward g k U H₀ ψ φ i κ := by
  rw [first_iff d p z q a l w]
  constructor
  · rintro ⟨i,c,u,v⟩
    refine ⟨i,c,u,?_⟩
    filter_upwards [v] with n b
    filter_upwards [b] with r f
    filter_upwards [f] with j t
    intro H P e
    apply (t H P e).trans
    rw [split_mass]
    have x : 0 ≤ Torus.beta g (α (ψ r)) := (div_pos (by norm_num) (mul_pos (p _) q)).le
    exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (weight_nonneg _ _ _) (le_max_left _ _)) (e.pos x _ _ _).le)
  rintro ⟨i,c,u,v⟩
  obtain ⟨C,y⟩ := d.unified
  have h : Scales α R g L ψ φ := ⟨p,z,a,q,l,y.mesh,y.volume⟩
  exact ⟨i,c-c/2,sub_pos.mpr (half_lt_self u),h.forward v (half_pos u)⟩

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
