import PairEdge

/-!
# Removing the stationary component of an approximate eigenvector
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

variable {ε : ℝ}

lemma normalize (h : excited A x) (i : 0 < ε)
    (v : ‖deviation A t a₀ x‖ < ε*‖x‖) :
    ∃ y, excited A y ∧ ‖y‖ = 1 ∧ ‖deviation A t a₀ y‖ < ε := by
  have b : 0 < ‖x‖ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt v) i.le
  let c : ℂ := (‖x‖:ℂ)⁻¹
  have j : ‖c‖ = ‖x‖⁻¹ := by simp [c]
  refine ⟨c • x,fun z e => ?_,by rw [norm_smul,j,inv_mul_cancel₀ b.ne'],?_⟩
  · rw [inner_smul_right,h _ e,mul_zero]
  rw [deviation,map_smul,smul_comm (a₀:ℂ),← smul_sub,norm_smul,j,inv_mul_lt_iff₀ b,mul_comm]
  exact v

lemma difference (A : CommonTime.Flow E) (t : ℝ≥0) (a : ℝ) (x : E) :
    ‖deviation A t a (x-A.T t x)‖ ≤ 2*‖deviation A t a x‖ := by
  have h : deviation A t a (x-A.T t x) = deviation A t a x - A.T t (deviation A t a x) := by
    simp only [deviation,map_sub,map_smul,smul_sub]
    abel
  rw [h,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (A.contract _ _))

theorem exciting (i : 0 ≤ a₀) (j : a₀ < 1) (h : Approx A t a₀) (ε : ℝ) (p : 0 < ε) :
    ∃ y, excited A y ∧ ‖y‖ = 1 ∧ ‖deviation A t a₀ y‖ < ε := by
  have k := sub_pos.mpr j
  obtain ⟨x,v,u⟩ := h (min ((1-a₀)/2) (ε*(1-a₀)/4)) (by positivity)
  obtain ⟨m,n⟩ := lt_min_iff.mp u
  have b := norm_le_norm_sub_add (A.T t x) ((a₀:ℂ) • x)
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg i,v,mul_one] at b
  have a := norm_sub_norm_le x (A.T t x)
  rw [v] at a
  have d : (1-a₀)/2 < ‖x-A.T t x‖ := by
    unfold deviation at m
    linarith only [b,m,a]
  have q : excited A (x - A.T t x) := fun z e => by rw [inner_sub_right,← A.symm,e t,sub_self]
  refine normalize q p ((difference _ _ _ _).trans_lt ?_)
  linarith only [n,mul_lt_mul_of_pos_left d p]

#print axioms normalize
#print axioms difference
#print axioms exciting

end YMCS.Marked.InfiniteBox.SpectralPair
