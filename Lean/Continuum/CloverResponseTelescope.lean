import CloverResponseRibbon
/-! Local replacement for any number of marks. All determinant covariances are retained in a signed sum. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}

lemma step_cost (h : Islands B F) (β : ℝ) (k : ℤ) (i : Fin n) :
    prodMean β k (stage B F β i.val) - prodMean β k (stage B F β (i.val+1)) =
      debit (B i) β k (F i) (others B F β i) := by
  simp only [prodMean,before,after_one]
  exact swap_cost _ β k (h.cont i) (others_cont h β i) (others_away h β i)

theorem replace_all (h : Islands B F) (β : ℝ) (k : ℤ) :
    prodMean β k F - prodMean β k (fun i => relax (B i) β (F i)) =
      ∑ i, debit (B i) β k (F i) (others B F β i) := by
  let g (m : ℕ) := prodMean β k (stage B F β m)
  have s : (∑ i : Fin n, (g i.val - g (i.val+1))) = g 0 - g n := by
    rw [Fin.sum_univ_eq_sum_range (fun i => g i - g (i+1)),sum_range_sub']
  have a : stage B F β 0 = F := by funext i; simp [stage]
  have b : stage B F β n = fun i => relax (B i) β (F i) := by
    funext i
    exact if_pos i.isLt
  unfold g at s
  rw [a,b] at s
  rw [← s]
  exact sum_congr rfl fun i _ => step_cost h β k i

theorem pure_all (h : Islands B F) (β : ℝ) :
    prodMean β 0 F = prodMean β 0 (fun i => relax (B i) β (F i)) := by
  apply sub_eq_zero.mp
  rw [replace_all h]
  simp [debit,defect_zero]

end YMCS.Marked.Replicas
end
