import SignedFiveSecant
/-! Uniform second-order remainders at the improved derivative scale. -/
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

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {i : Fin n} {X : Samples n} {z : ℂ}

variable {J J₀ : (Field N → ℂ) → ℂ} {y : Site N} {l : List (Fin n)}
variable {u₀ v₀ z₀ w₀ : ℂ} {C E ε : ℝ} {R R₁ : Selection}

lemma Tangent.more (a : Tangent q K f g) (e : K ≤ B) : Tangent q B f g :=
  fun b h₀ c y => (a b h₀ c y).trans (mul_le_mul_of_nonneg_right e (sq_nonneg _))

lemma hot_small (q : Mesh 1) (d : ℕ) :
    heatFee d / scaleCount q ≤ heatFee d := by
  exact div_le_self (zero_le_one.trans (heat_ge d)) (by linarith [ref_ge q])

theorem diag_modulus (k : ℤ) (l : L ∈ sizes) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ q in approach thermalNode L,
      Tangent q (C * scaleCount q ^ 4) (diffMean k q) (diffDrive k q) := by
  obtain ⟨V,u₁,r₀⟩ := pays_both L
  obtain ⟨B,p₀,g₀⟩ := hot_census k l (show 0 < 3 by decide)
  obtain ⟨A,v₁,e⟩ := hot_census k (L:=fun _ => 1) (fun _ => zero_lt_one) (show 0 < 3 by decide)
  have z₁ := zero_le_one.trans (heat_ge 3)
  have p₁ := deriv_pos p₀ 2
  have p₂ := deriv_pos v₁ 2
  refine ⟨heatFee 3 * (derivBill B 2 + derivBill A 2)*(V * heatFee 3)^2,by positivity,?_⟩
  filter_upwards [r₀,wide_eventually l,ref_wide L,g₀,(ref_grid_limit L).eventually e]
    with q y a z m₀ n₀
  have g₁ := div_nonneg z₁ (count_positive q).le
  have t₁ := hot_mean (fun _ => cell_pos) g₁ p₀ a (heat_count q y.1 3) m₀
    (h:=2) le_rfl 0 (diag 0)
  have t₂ := hot_mean (fun _ => cell_pos) g₁ v₁ z (heat_count q y.2 3) n₀
    (h:=2) le_rfl 0 (diag 0)
  have d₀ := zero_le_one.trans (heat_scale_ge q u₁ 3)
  have t := t₁.sub t₂
  rw [← mul_add] at t
  have s₀ := t.more d₀ (mul_le_mul_of_nonneg_right (hot_small q 3) (add_nonneg p₁ p₂))
  apply (secant_bound (g:=diffDrive k q) s₀ (by positivity) (fun _ b =>
    (meanDrive_deriv k _ _ (cell_pos b)).sub (meanDrive_deriv k _ _ (cell_pos b)))).more
  exact le_of_eq (by ring)

end YMCS.Marked.Shell.LocalPhase
end
