import SignedFiveRecenter
/-! At most one factor is lost when changing a constant centering term. -/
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

variable {n i : ℕ} {v u B C δ : ℝ} {f : Probe}
variable {x : Fin n → Site N} {s : Fin n → Probe} {t : Fin n → ℝ}
variable {A : Fin n → Field N → ℂ}

variable {D : Fin n → Field N → ℂ} {c d : Fin n → ℂ}

lemma Joint.single_center (q : Joint β k x v C u) (b : 1 ≤ C)
    (h : ∀ j, Box 7 (A j)) (g : ∀ j, Box 7 (D j)) (p : Fin n)
    (s : ∀ j, j ≠ p → D j = A j) (z : ℂ) (l : ‖z‖ ≤ u)
    (e : ∀ U, A p U - D p U = z/((C+2:ℝ):ℂ)) :
    ‖expectation β k (scatter x A) - expectation β k (scatter x D)‖ ≤ u := by
  have a : 0 < C+2 := by linarith
  rw [scatter_diff β k x p h g s,one_entry _ p _ e,left_factor,norm_mul,norm_div,
    Complex.norm_real,Real.norm_of_nonneg a.le,div_mul_eq_mul_div,div_le_iff₀ a]
  exact mul_le_mul l ((q.raw _ (unitAt_box h p)).trans (by linarith))
    (norm_nonneg _) ((norm_nonneg _).trans l)

lemma Joint.replace_centers (q : Joint β k x v C u) (b : 1 ≤ C)
    (h : ∀ j, Box 7 (A j)) (a : ∀ j, ‖c j‖ ≤ C+1) (f : ∀ j, ‖d j‖ ≤ C+1)
    (w : ∀ j, ‖d j - c j‖ ≤ u) :
    ‖expectation β k (scatter x (rebase C A c)) -
      expectation β k (scatter x (rebase C A d))‖ ≤ n*u := by
  have g (j) := (h j).centered b (a j)
  have y (j) := (h j).centered b (f j)
  refine telescope _ _ (fun F => expectation β k (scatter x F)) fun S p t => ?_
  refine q.single_center b (mix_box g y S) (mix_box g y (insert p S)) p ?_
    _ (w p) ?_
  · intro j e
    simp [mixing,e]
  intro U
  simp only [mixing,if_neg t,mem_insert_self,if_true,rebase,offCenter]
  ring

end YMCS.Marked.Shell.LocalPhase
end
