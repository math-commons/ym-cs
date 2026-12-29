import SignedFiveHeatJet
/-! Reprice energy insertions uniformly across the reference cell. -/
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

variable {A Z₀ : ℝ} {X : Samples n}

lemma scale_below (e : b ∈ betaCell q) : scaleCount q ≤ b := by
  have y := e.1
  unfold leftEnd at y
  linarith [ref_ge q]

theorem hot_census (k : ℤ) (l : L ∈ sizes) (h₀ : 0 < d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ q in approach thermalNode L,
      HeatCensus q.sides k (betaCell q) d (heatFee d / scaleCount q) B := by
  obtain ⟨B,p,g⟩ := all_products k l h₀
  refine ⟨baseBound d B,zero_le_one.trans (base_ge _ p.le),?_⟩
  filter_upwards [all_mesh g] with q x b e n y F a
  have m₀ := x b e
  rw [re_beta] at m₀
  have u₀ := zero_le_one.trans (heat_ge d)
  exact (a.bound m₀ (cell_pos e) h₀ y).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg u₀ (cell_pos e).le)
      (div_le_div_of_nonneg_left u₀ (count_positive q) (scale_below e)) _)
    (zero_le_one.trans (base_ge _ p.le)))

lemma heat_count (q : Mesh 1) (v : paysCount N (D * scaleCount q ^ 3)) (d : ℕ) :
    (Fintype.card (Site N) : ℝ)*(heatFee d / scaleCount q) ≤
      D * heatFee d * scaleCount q ^ 2 := by
  have y := count_positive q
  have a := zero_le_one.trans (heat_ge d)
  exact (mul_le_mul_of_nonneg_right v (div_nonneg a y.le)).trans_eq (by field_simp)

end YMCS.Marked.Shell.LocalPhase
end
