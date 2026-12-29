import PairExcited

/-!
# The subunit approximate spectrum persists under all compact corrections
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


def Essential (A : CommonTime.Flow E) (t : ℝ≥0) (a : ℝ) :=
  ∀ K : E →L[ℂ] E, IsCompactOperator K → ∀ ε : ℝ, 0 < ε →
    ∃ x, excited A x ∧ ‖x‖ = 1 ∧ ‖deviation A t a x‖ < ε ∧ ‖K x‖ < ε

theorem Essential.perturb (h : Essential A t a₀)
    (K : E →L[ℂ] E) (v : IsCompactOperator K) (ε : ℝ) (i : 0 < ε) :
    ∃ x, excited A x ∧ ‖x‖ = 1 ∧ ‖(A.T t-K) x - (a₀:ℂ) • x‖ < ε := by
  obtain ⟨x,e,u,w,m⟩ := h K v (ε/2) (half_pos i)
  refine ⟨x,e,u,?_⟩
  rw [sub_apply,sub_right_comm]
  exact (norm_sub_le _ _).trans_lt ((add_lt_add w m).trans_eq (add_halves _))

theorem Essential.approx (h : Essential A t a₀) : Approx A t a₀ := by
  intro ε i
  obtain ⟨x,_,b,c,_⟩ := h 0 isCompactOperator_zero ε i
  exact ⟨x,b,c⟩

variable [CompleteSpace E]

lemma translate (p : Scalar l r) (a : Action φ U) (g : Theory l A φ)
    (v : excited A x) (b : ℝ) : excited A (U (axis 0 b) x) := by
  obtain ⟨_,_,o,z⟩ := scalar_gap p
  intro y h
  have c := a.inner g.products (axis 0 b) y x
  rwa [fixed_axis p a g o (z g) (by decide : (0:Axis) ≠ 2) y h b,v _ h] at c

theorem essential (p : Scalar l r) (g : Theory l A φ)
    (i : 0 ≤ a₀) (j : a₀ < 1) (h : Approx A t a₀) : Essential A t a₀ := by
  intro K v ε e
  obtain ⟨U,a⟩ := Space.action g.products
  obtain ⟨x,d,u,c⟩ := exciting i j h ε e
  obtain ⟨f,_,b⟩ := loses p a g v x d
  obtain ⟨n,y⟩ := (b.norm.eventually (gt_mem_nhds (by rwa [norm_zero] : ‖(0:E)‖ < ε))).exists
  let z := axis 0 (f n)
  refine ⟨U z x,translate p a g d _,(a.norm g.products _ _).trans u,?_,y⟩
  rw [deviation,← a.time g,← map_smul,← map_sub,a.norm g.products]
  exact c

theorem essential_iff (p : Scalar l r) (g : Theory l A φ)
    (i : 0 ≤ a₀) (j : a₀ < 1) : Essential A t a₀ ↔ Approx A t a₀ :=
  ⟨Essential.approx,essential p g i j⟩

#print axioms Essential.perturb
#print axioms Essential.approx
#print axioms translate
#print axioms essential
#print axioms essential_iff

end YMCS.Marked.InfiniteBox.SpectralPair
