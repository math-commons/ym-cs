import StripCutWordRectSmear
/-! A normalized average over transverse staple replacements stays within the bounded test class. No time links enter the average. -/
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
namespace Rectangle
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open scoped Classical
variable {N : Shape} {A B : ℕ} {g : ℝ} {k : ℤ}

open scoped Classical

def spread (x : Base N) (m n r : ℕ) : Mask (Links N) where
  f X := (∑ s : Choices N r, (mask x m n).f (modify s X)) / Fintype.card (Choices N r)
  meas := by
    refine (Finset.measurable_fun_sum _ (fun s _ =>
      (mask x m n).meas.comp (modify_cont s).measurable)).div_const _
  pos X := div_nonneg (sum_nonneg fun _ _ => (mask x m n).pos _) (Nat.cast_nonneg _)
  hi X := by
    have e : (0:ℝ) < Fintype.card (Choices N r) := by exact_mod_cast Fintype.card_pos
    refine (div_le_one e).mpr ?_
    exact (sum_le_sum (s := univ) (fun s _ => (mask x m n).hi (modify s X))).trans_eq
      (by simp)

theorem spread_gauge (x : Base N) (m n r : ℕ) (X : Links N) (G : Line N) :
    (spread x m n r).f (Bridge.rotate src dst G X) = (spread x m n r).f X := by
  simp only [spread,modify_gauge,invariant]

theorem spread_zero (x : Base N) (m n : ℕ) (X : Links N) :
    (spread x m n 0).f X = (mask x m n).f X := by
  have e : (0:ℝ) < Fintype.card (Choices N 0) := by exact_mod_cast Fintype.card_pos
  simp only [spread,modify_zero,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ e.ne'

end Rectangle

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
