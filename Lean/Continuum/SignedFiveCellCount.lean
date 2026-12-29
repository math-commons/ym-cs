import SignedFivePowerJet
import SignedFiveScaleNoise
/-! A common derivative scale can cover both lattices. -/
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

def paysCount (N : Shape) (D : ℝ) := (Fintype.card (Site N) : ℝ) ≤ D

lemma pays_eventually (L : Period) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ᶠ q in approach thermalNode L, paysCount q.sides (V*scaleCount q^3) := by
  have x : Tendsto (id : Mesh 1 → Mesh 1) (approach thermalNode L)
      (approach thermalNode L) := tendsto_id
  obtain ⟨W,g⟩ := exists_gt (max (MarkFlow.boxRatio L) 1)
  obtain ⟨l,r₀⟩ := max_lt_iff.mp g
  refine ⟨W*5^3,by linarith,?_⟩
  filter_upwards [(MarkFlow.ratio_limit x).eventually (gt_mem_nhds l)] with q a
  have e : Forest.count q.sides ≤ W * beta 1 q.a ^ 3 :=
    (div_le_iff₀ (pow_pos (cell_pos (cell_in q)) _)).mp a.le
  refine e.trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (cell_pos (cell_in q)).le (cell_upper (cell_in q)) 3) (by linarith)

lemma pays_both (L : Period) :
    ∃ V : ℝ, 1 ≤ V ∧ ∀ᶠ q in approach thermalNode L, paysCount q.sides (V*scaleCount q^3) ∧
      paysCount (cube q.ref) (V*scaleCount q^3) := by
  obtain ⟨V,e,h₀⟩ := pays_eventually L
  obtain ⟨W,_,l⟩ := pays_eventually (fun _ => 1)
  refine ⟨max V W,e.trans (le_max_left _ _),?_⟩
  filter_upwards [h₀,(ref_grid_limit L).eventually l] with q a b
  have u := pow_nonneg (count_positive q).le 3
  exact ⟨le_trans a (mul_le_mul_of_nonneg_right (le_max_left V W) u),
    le_trans b (mul_le_mul_of_nonneg_right (le_max_right V W) u)⟩

lemma scale_ge (q : Mesh 1) (e : 1 ≤ D) : 1 ≤ D*scaleCount q^3 :=
  one_le_mul_of_one_le_of_one_le e (one_le_pow₀ (by linarith [ref_ge q]))

end YMCS.Marked.Shell.LocalPhase
end
