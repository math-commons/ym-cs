import CloverShellCutBand
/-! Uniform estimate per clover band, decaying at the same geometric rate on every sufficiently fine torus. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}

theorem band_rate (k : ℤ) (h : L ∈ sizes) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ (p : Label) (σ : ℝ),
      |σ| ≤ 1 → ∀ j : ℕ, readout (beta 1 o.a) k o.sides (band (beta 1 o.a) p σ j) ≤
        Real.exp (B - j/32) := by
  obtain ⟨δ,B,_,b,v⟩ := signed_hot k h
  refine ⟨B,b,?_⟩
  filter_upwards [v] with o e p σ a j
  have g := beta_pos o
  refine (e _ _ (band_block _ _ _ _) (band_hot g p a j (blocks_pos δ o))).trans_eq ?_
  congr 2
  field_simp
  ring

lemma wedge_step (t : ℝ) :
    wedge t = max 0 t - max 0 (t-1) := by
  unfold wedge
  rcases le_total t 0 with h|h
  · rw [max_eq_left h,max_eq_left (by linarith : t-1 ≤ 0),min_eq_right zero_le_one,sub_zero]
  rw [max_eq_right h]
  rcases le_total t 1 with q|q
  · rw [min_eq_right q,max_eq_left (by linarith : t-1 ≤ 0),sub_zero]
  rw [min_eq_left q,max_eq_right (sub_nonneg.mpr q)]
  ring

end Unpaired

end YMCS.Marked.Shell
end
