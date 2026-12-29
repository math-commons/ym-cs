import SignedFiveBetaCell
/-! Every move inside a closed cell preserves the limiting physical periods. -/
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

lemma ref_infty (L : Period) :
    Tendsto scaleCount (approach thermalNode L) atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [(beta_large L).eventually (eventually_ge_atTop (4*K+2))] with q v
  have e := (cell_in q).2
  unfold rightEnd at e
  linarith

lemma cell_move (e : b ∈ betaCell q) : |q.a*b - 4| ≤ 4*q.a := by
  have p := cell_in q
  have y : q.a * beta 1 q.a = 4 := by
    rw [beta,mul_one,mul_div_cancel₀ _ q.pos.ne']
  obtain ⟨l,r₀⟩ := e
  obtain ⟨u₀,v₀⟩ := p
  unfold leftEnd at l u₀
  unfold rightEnd at r₀ v₀
  rw [abs_le]
  constructor
  · linarith only [y,mul_le_mul_of_nonneg_left (show beta 1 q.a ≤ b+4 by linarith) q.pos.le]
  linarith only [y,mul_le_mul_of_nonneg_left (show b ≤ beta 1 q.a+4 by linarith) q.pos.le]

lemma grid_factor (h : Tendsto Q G₁ (approach thermalNode L))
    (e : ∀ i, u₁ i ∈ betaCell (Q i)) :
    Tendsto (fun i => (regrid (Q i) (u₁ i) (e i)).a/(Q i).a) G₁ (𝓝 1) := by
  have x := ((spacing L).comp h).const_mul 4
  rw [mul_zero] at x
  have y : Tendsto (fun i => (Q i).a * u₁ i) G₁ (𝓝 4) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun i => cell_move (e i)) x
  have z := (tendsto_const_nhds (x:=(4:ℝ))).div y (by norm_num)
  rw [div_self (by norm_num : (4:ℝ) ≠ 0)] at z
  exact z.congr fun i => by simp only [Pi.div_apply,regrid,div_div,mul_comm]

end YMCS.Marked.Shell.LocalPhase
end
