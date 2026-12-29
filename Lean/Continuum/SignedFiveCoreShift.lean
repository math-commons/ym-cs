import SignedFiveCloseLaw
/-! Telescope the replacement of the means in a general nearby signed law. -/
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


variable {n j : ℕ} {v u B C l c t : ℝ} {q : Mesh 1}
variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}
variable {J : (Field N → ℂ) → ℂ}

variable {D : Fin n → Field N → ℂ} {c d : Fin n → ℂ}

lemma Nearby.single_center (q : Nearby β k x J C u) (b : 1 ≤ C)
    (h : ∀ j, Box 7 (A j)) (g : ∀ j, Box 7 (D j)) (p : Fin n)
    (s : ∀ j, j ≠ p → D j = A j) (z : ℂ) (l : ‖z‖ ≤ u)
    (e : ∀ U, A p U - D p U = z/((C+2:ℝ):ℂ)) :
    ‖expectation β k (scatter x A) - expectation β k (scatter x D)‖ ≤ u := by
  have a : 0 < C+2 := by linarith
  rw [scatter_diff β k x p h g s,one_entry _ p _ e,left_factor,norm_mul,norm_div,
    Complex.norm_real,Real.norm_of_nonneg a.le,div_mul_eq_mul_div,div_le_iff₀ a]
  exact mul_le_mul l ((q.raw _ (unitAt_box h p)).trans (by linarith))
    (norm_nonneg _) ((norm_nonneg _).trans l)

lemma Nearby.replace_centers (q : Nearby β k x J C u) (b : 1 ≤ C)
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

def changedMean (J : (Field N → ℂ) → ℂ) (x : Fin n → Site N) (A : Fin n → Field N → ℂ) :=
  fun j => J (marginal x A j)

theorem Nearby.centered (q : Nearby β k x J C u) (b : 1 ≤ C) (d : u ≤ 1)
    (h : ∀ j, Box 7 (A j)) :
    ‖J (scatter x (rebase C A (changedMean J x A))) -
      expectation β k (scatter x (rebase C A (means β k x A)))‖ ≤ ((n:ℝ)+1)*u := by
  have a (j) : ‖means β k x A j‖ ≤ C+1 := by
    rw [means,← as_marginal]
    exact (q.raw _ (isolated_box h j)).trans (by linarith)
  have f (j) : ‖changedMean J x A j‖ ≤ C+1 := by
    rw [changedMean,← as_marginal]
    exact q.bound d (isolated_box h j)
  have w (j) : ‖changedMean J x A j - means β k x A j‖ ≤ u := by
    rw [changedMean,means,← as_marginal]
    exact q.close _ (isolated_box h j)
  have y := q.replace_centers b h a f w
  rw [norm_sub_rev] at y
  rw [add_mul,one_mul,add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ y)
  exact q.close _ (fun j => (h j).centered b (f j))

end YMCS.Marked.Shell.LocalPhase
end
