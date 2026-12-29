import EnergyGram

/-!
# Removing a vector-dependent prefactor by symmetry and iteration
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate NNReal
namespace YMCS.Marked.InfiniteBox.Doubling

variable {K M : Table} {i j a b p q n l r : ℕ} {c C B μ : ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {h k : ι → ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : CommonTime.Flow E} {φ : StateWord → E} {s t : ℝ≥0} {x y : E}

variable {R : E →L[ℂ] E} {f : ℕ → ℝ} {v : ℕ → E}

def Symmetric (R : E →L[ℂ] E) := ∀ x y, ⟪R x,y⟫_ℂ = ⟪x,R y⟫_ℂ

lemma Symmetric.square (w : Symmetric R) (x : E) :
    ‖R x‖^2 ≤ ‖x‖ * ‖R (R x)‖ := by
  have e : ‖⟪x,R (R x)⟫_ℂ‖ ≤ ‖x‖ * ‖R (R x)‖ := norm_inner_le_norm x (R (R x))
  rw [← w,inner_self_eq_norm_sq_to_K,norm_pow] at e
  simpa using e

lemma Symmetric.next (w : Symmetric R) (p : 0 ≤ B) (t : B * ‖x‖ < ‖R x‖) :
    B * ‖R x‖ < ‖R (R x)‖ := by
  have a : 0 < ‖R x‖ := lt_of_le_of_lt (mul_nonneg p (norm_nonneg _)) t
  apply lt_of_mul_lt_mul_left _ (norm_nonneg x)
  rw [← mul_assoc,mul_comm ‖x‖]
  exact (mul_lt_mul_of_pos_right t a).trans_le ((sq _).ge.trans (w.square x))

lemma Symmetric.forces (w : Symmetric R) (p : 0 ≤ B) (t : B * ‖x‖ < ‖R x‖) (n : ℕ) :
    B^n * ‖x‖ ≤ ‖(R^n) x‖ := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,mul_assoc,show (R^n*R) x = (R^n) (R x) by rfl]
    exact (mul_le_mul_of_nonneg_left t.le (pow_nonneg p _)).trans (ih (w.next p t))

def Controlled (R : E →L[ℂ] E) (c : ℝ) (x : E) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(R^n) x‖ ≤ c^n * C

theorem Controlled.bound (h : Controlled R c x) (w : Symmetric R) (e : 0 ≤ c) :
    ‖R x‖ ≤ c*‖x‖ := by
  by_contra! t
  have p : 0 < ‖x‖ := norm_pos_iff.mpr (fun a => by simp [a] at t)
  obtain ⟨B,u,v⟩ := exists_between ((lt_div_iff₀ p).mpr t)
  have b := e.trans_lt u
  have q := w.forces b.le ((lt_div_iff₀ p).mp v)
  obtain ⟨D,_,i⟩ := h
  have y := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg e b.le)
    ((div_lt_one b).mpr u)).mul_const D
  rw [zero_mul] at y
  refine p.not_ge (ge_of_tendsto' y fun n => ?_)
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact (q n).trans (i n)

lemma Controlled.span (h : ∀ x, Controlled R c (φ x))
    (b : y ∈ Submodule.span ℂ (Set.range φ)) : Controlled R c y := by
  induction b using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i
  | zero => exact ⟨0,le_rfl,by simp⟩
  | add x y _ _ a b =>
    obtain ⟨X,i,g⟩ := a
    obtain ⟨Y,j,k⟩ := b
    refine ⟨X+Y,add_nonneg i j,fun n => ?_⟩
    rw [map_add,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (g n) (k n))
  | smul z x _ a =>
    obtain ⟨X,i,g⟩ := a
    refine ⟨‖z‖*X,by positivity,fun n => ?_⟩
    rw [map_smul,norm_smul,mul_left_comm _ ‖z‖]
    exact mul_le_mul_of_nonneg_left (g n) (norm_nonneg _)

theorem Controlled.all (h : ∀ x, Controlled R c (φ x))
    (w : Symmetric R) (e : 0 ≤ c) (a : Realizes l φ) (y : E) : ‖R y‖ ≤ c*‖y‖ := by
  have v : IsClosed {x : E | ‖R x‖ ≤ c*‖x‖} :=
    isClosed_le R.continuous.norm (continuous_const.mul continuous_norm)
  exact closure_minimal (fun _ b => (Controlled.span h b).bound w e) v (a.dense y)

#print axioms Symmetric.square
#print axioms Symmetric.next
#print axioms Symmetric.forces
#print axioms Controlled.bound
#print axioms Controlled.span
#print axioms Controlled.all

end YMCS.Marked.InfiniteBox.Doubling
