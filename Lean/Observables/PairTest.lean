import PairOperator

/-!
# Testing spectral exclusion by the physical pair limit
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate NNReal
namespace YMCS.Marked.InfiniteBox.SpectralPair

open Doubling
variable {K M : Table} {i j a b p q n l r : ℕ} {c C B μ : ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {h k : ι → ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : CommonTime.Flow E} {φ : StateWord → E} {s t : ℝ≥0} {x y : E}

variable {a₀ δ : ℝ}

open Torus
open ThermalBound (Scalar)
open Space Half
open CommonTime (excited invariant Gap)
variable {m : ℕ} {P Q : Plan m} {w : StateWord} {L d e f g : ℝ}
variable {U : Period → E →L[ℂ] E}

variable [CompleteSpace E]

lemma exclusion (p : Scalar l r) (a : Action φ U) (g : Theory l A φ)
    (o : 0 < μ) (z : Gap A μ) (q : Doubling.Room w.data B) (i : 0 ≤ a₀) (j : a₀ ≤ 1)
    (e : Away A s (a₀^2) δ) : Exclusion (Doubling.gram (vectors A φ q s)) a₀ δ := by
  refine ⟨⟨?_,controlled_table p a g o z q s⟩,?_,i,j⟩
  · intro I _ u h k m n
    exact ge_of_tendsto' (norm_limit p a g o z q s u h k m n) fun _ => sq_nonneg _
  intro I _ u h k m n
  rw [defect_test,defect]
  have y := trial_limit p a g o z q s u h k m n 1
  have b := trial_limit p a g o z q s u h k m n 2
  simp only [one_smul] at y
  simp only [two_smul] at b
  refine ge_of_tendsto' ((b.sub (y.const_mul (2*a₀^2))).add
    ((norm_limit p a g o z q s u h k m n).const_mul ((a₀^2)^2-δ^2))) fun L => ?_
  have hL := e (trial φ w s u h k m n L)
  rw [distance_formula] at hL
  linarith only [hL]

theorem select_bound (p : Scalar l r) (g : Theory l A φ)
    (i : 0 ≤ a₀) (j : a₀ ≤ 1) (v : 0 ≤ δ) (m : δ ≤ 1) (e : Away A s (a₀^2) δ)
    (x : E) : ‖select A s a₀ x‖ ≤ factor δ * ‖x‖ := by
  refine Controlled.all (φ := φ) (fun w => ?_) (symm A s a₀) (factor_nn v m) g.products x
  obtain ⟨U,a⟩ := Space.action g.products
  obtain ⟨_,_,o,z⟩ := scalar_gap p
  obtain ⟨B,q⟩ := Doubling.room w.data
  exact controls (give_gram g q s) (exclusion p a g o (z g) q i j e) v m

theorem squared (p : Scalar l r) (g : Theory l A φ)
    (i : 0 ≤ a₀) (j : a₀ ≤ 1) (w : Approx A s a₀) : Approx A s (a₀^2) := by
  by_contra h
  obtain ⟨δ,v,m,e⟩ := no_approx h
  refine no_away w (show 0 < δ/4 by positivity) fun x => ?_
  have b := (Complex.re_le_norm (⟪x,select A s a₀ x⟫_ℂ)).trans
    ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (select_bound p g i j v.le m e x) (norm_nonneg _)))
  rw [select_form,factor] at b
  linarith only [b,sq_nonneg (δ*‖x‖)]

#print axioms exclusion
#print axioms select_bound
#print axioms squared

end YMCS.Marked.InfiniteBox.SpectralPair
