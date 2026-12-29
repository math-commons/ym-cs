import SignedFiveCenters
/-! Use the same retained event to recompute each individual mean and the joint product. -/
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

def marginal (x : Fin n → Site N) (A : Fin n → Field N → ℂ) (j : Fin n) (U : Field N) :=
  A j (slide (x j-pivot N) U)

def isolated (A : Fin n → Field N → ℂ) (j p : Fin n) :=
  if p = j then A j else (fun _ => (1:ℂ))

lemma isolated_box (h : ∀ j, Box 7 (A j)) (j p : Fin n) : Box 7 (isolated A j p) := by
  unfold isolated
  split
  · exact h _
  exact unit_box _

lemma as_marginal (x : Fin n → Site N) (A : Fin n → Field N → ℂ) (j : Fin n) :
    scatter x (isolated A j) = marginal x A j := by
  funext U
  rw [scatter,prod_eq_single j]
  · simp [isolated,marginal]
  · intro p _ e
    simp [isolated,e]
  simp

def means (β : ℝ) (k : ℤ) (x : Fin n → Site N) (A : Fin n → Field N → ℂ) :=
  fun j => expectation β k (marginal x A j)

def newMeans (β : ℝ) (k : ℤ) (x : Fin n → Site N) (v : ℝ) (A : Fin n → Field N → ℂ) :=
  fun j => law β k x v (marginal x A j)

theorem Joint.centered (q : Joint β k x v C u) (b : 1 ≤ C) (d : u ≤ 1)
    (h : ∀ j, Box 7 (A j)) :
    ‖law β k x v (scatter x (rebase C A (newMeans β k x v A))) -
      expectation β k (scatter x (rebase C A (means β k x A)))‖ ≤ ((n:ℝ)+1)*u := by
  have a (j) : ‖means β k x A j‖ ≤ C+1 := by
    rw [means,← as_marginal]
    exact (q.raw _ (isolated_box h j)).trans (by linarith)
  have f (j) : ‖newMeans β k x v A j‖ ≤ C+1 := by
    rw [newMeans,← as_marginal]
    exact q.bound d (isolated_box h j)
  have w (j) : ‖newMeans β k x v A j - means β k x A j‖ ≤ u := by
    rw [newMeans,means,← as_marginal]
    exact q.close _ (isolated_box h j)
  have y := q.replace_centers b h a f w
  rw [norm_sub_rev] at y
  rw [add_mul,one_mul,add_comm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ y)
  exact q.close _ (fun j => (h j).centered b (f j))

end YMCS.Marked.Shell.LocalPhase
end
