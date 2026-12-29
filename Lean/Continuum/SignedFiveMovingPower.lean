import SignedFiveMovingCheck
/-! A positive power of the actual lattice spacing is summable down the chosen sequence. -/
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

variable {δ : ℝ} {P : Mesh 1 → Prop} {Y₁ : ι → ℝ → ℂ}

variable {G₂ : Filter ι} {H : ι → ι} {T U : ι → ℂ}

variable {R R₁ : Selection}

variable {A : ℕ → Mesh 1} {D₀ : ℕ → ℝ}

variable {E Y : Type} [MetricSpace E] [MetricSpace Y] {H₀ : Y → ℕ → E} {x : Y}
variable {c₀ : ℕ → ℝ} {γ C : ℝ} {F₀ : ι → E} {f₀ : ι → Y}

lemma rung_cost (d : ℕ) (γ : ℝ) :
    (ladderUnit d).a ^ γ = (((2:ℝ)⁻¹)^γ)^(d+1) := by
  change ((ladderCount d:ℝ)⁻¹) ^ γ = _
  rw [ladderCount,Nat.cast_pow,Nat.cast_ofNat,← inv_pow,← Real.rpow_natCast_mul (by positivity),
    mul_comm,Real.rpow_mul_natCast (by positivity)]

lemma rung_series (C : ℝ) (p : 0 < γ) :
    Summable (fun d => C * (ladderUnit d).a ^ γ) := by
  have h₀ := summable_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹) γ)
    (Real.rpow_lt_one (by norm_num) (by norm_num) p)
  simp_rw [rung_cost]
  exact ((summable_nat_add_iff 1).mpr h₀).mul_left C

theorem MovingPower.check (h₀ : MovingPower G₁ Q f₀ x H₀ F₀)
    (a : Tendsto Q G₁ (approach thermalNode L)) : MovingCheck G₁ Q f₀ x H₀ F₀ := by
  obtain ⟨C,γ,v₁,p,l,e⟩ := h₀
  have y := (((spacing L).comp a).rpow_const_nhds_zero p).const_mul C
  rw [mul_zero] at y
  refine ⟨⟨_,rung_series C p,fun d => ?_,l⟩,squeeze_zero' (.of_forall fun _ => dist_nonneg) e y⟩
  exact mul_nonneg v₁ (Real.rpow_nonneg (ladderUnit d).pos.le _)

end YMCS.Marked.Shell.LocalPhase
end
