import SignedFiveSampledLimit
import SignedFiveMeasuredLimit
/-! An arbitrarily small slack in the side exponent pays for a whole shift within a coupling cell. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {ε w : ℝ} {X : Samples n}

variable {ι : Type} {G₁ : Filter ι} {Q : ι → Mesh 1} {u₁ : ι → ℝ}

open MarkFlow
variable {o : ℕ+} {θ φ τ : ℝ} {z : ℂ}

lemma cell_stride (a : 0 ≤ θ) (v : θ < φ) (L : Period) (d : ℕ) :
    ∀ᶠ q in approach thermalNode L, ∀ b, ∀ e : b ∈ betaCell q,
      radixStep d θ (regrid q b e) ∣ radixStep d φ q := by
  have g := ((spacing L).rpow_const_nhds_zero (sub_pos.mpr v)).const_mul ((2:ℝ)^θ)
  rw [mul_zero] at g
  filter_upwards [(spacing L).eventually (gt_mem_nhds zero_lt_one),
    g.eventually (gt_mem_nhds zero_lt_one)] with q u y b e
  apply pow_dvd_pow
  apply Nat.log_mono_right
  apply max_le_max le_rfl
  apply Nat.floor_mono
  have c₀ : 0 < (regrid q b e).a := (regrid q b e).pos
  rw [Real.rpow_neg c₀.le,← Real.inv_rpow c₀.le]
  have r₀ : (regrid q b e).a⁻¹ ≤ 2*q.a⁻¹ := by
    have t₁ := (abs_le.mp (cell_move e)).2
    change (4/b)⁻¹ ≤ _
    rw [inv_div,← div_eq_mul_inv,div_le_div_iff₀ (by norm_num) q.pos]
    linarith
  refine (Real.rpow_le_rpow (inv_nonneg.mpr c₀.le) r₀ a).trans ?_
  rw [Real.mul_rpow (by norm_num) (inv_nonneg.mpr q.pos.le),Real.inv_rpow q.pos.le,
    Real.rpow_neg q.pos.le,← div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos q.pos θ),
    inv_mul_eq_div,le_div_iff₀ (Real.rpow_pos_of_pos q.pos φ)]
  change 2^θ * q.a^(φ-θ) < 1 at y
  rw [Real.rpow_sub q.pos,← mul_div_assoc,div_lt_iff₀ (Real.rpow_pos_of_pos q.pos θ),
    one_mul] at y
  exact y.le

end YMCS.Marked.Shell.LocalPhase
end
