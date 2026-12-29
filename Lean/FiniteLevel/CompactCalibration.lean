import CompactDepthBounds

/-!
# Fixed exponential margins sufficient at every cutoff depth
Use αᵢ = ρ βᵢ and C ≥ ℓ^d for a return delay d. No sum over the number
of ultraviolet steps appears in the estimate.
-/
set_option autoImplicit false
noncomputable section
open Real
namespace YMCS.Marked.FiniteLevel.Depth

variable {N i : ℕ} {D : Data} {C : ℝ} {α : ℕ → ℝ}

def exponential (C : ℝ) (α : ℕ → ℝ) : Scales :=
  ⟨fun i => exp (4*C*α i),fun i => exp (α i)⟩

structure Margins (D : Data) (N : ℕ) (C : ℝ) (α : ℕ → ℝ) : Prop where
  one : 1 ≤ C
  large : ∀ i, i ≤ N → 4 ≤ α i
  cool : ∀ i, i < N → 2 * α (i+1) ≤ α i
  window : ∀ i, i < N → α (D.back i) ≤ C * α (i+1)
  phase : ∀ i, i < N → D.P i ≤ exp (α (i+1) / 2)
  failure : ∀ i, i < N → D.h i ≤ exp (-8*C*α i)
  delayed : ∀ i, i < N → D.err i ≤ exp (-4*C^2 * α (i+1))

lemma bump {u v : ℝ} (h : u + 3 ≤ v) : 4 * exp u ≤ exp v := by
  have d : (4:ℝ) ≤ exp 3 := by linarith only [add_one_le_exp 3]
  calc
    _ ≤ exp 3 * exp u := mul_le_mul_of_nonneg_right d (exp_pos _).le
    _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith only [h])

lemma Margins.size (h : Margins D N C α) (q : i ≤ N) : 4 ≤ C * α i := by
  have a := h.large i q
  exact a.trans (le_mul_of_one_le_left (by linarith only [a]) h.one)

theorem make_budget (h : Margins D N C α) : Budget D (exponential C α) N := by
  unfold exponential
  refine ⟨?_,fun i _ => exp_pos _,?_,?_,?_,?_,?_,?_⟩
  · intro i q
    linarith only [add_one_le_exp (4*C*α i),h.size q]
  · intro i q
    have a := h.large (i+1) q
    have d : (2:ℝ) ≤ exp (α (i+1)/2) := by
      linarith only [add_one_le_exp (α (i+1)/2),a]
    have z := (mul_le_mul_of_nonneg_left (h.phase i q) (by norm_num : (0:ℝ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_right d (exp_pos _).le)
    refine (mul_le_mul_of_nonneg_right z (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add]
    exact exp_le_exp.mpr (by linarith only [h.cool i q])
  · intro i q
    have a := h.large (i+1) q
    have m : α (i+1) ≤ α i := by linarith only [a,h.cool i q]
    have u := mul_nonneg (sub_nonneg.mpr h.one) (sub_nonneg.mpr m)
    dsimp
    rw [mul_assoc,← exp_add,← exp_add]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ) ≤ 4) (exp_pos _).le).trans
      (bump (by linarith only [h.cool i q,u,a]))
  · intro i q
    dsimp
    refine (mul_le_mul_of_nonneg_right (h.failure i q) (sq_nonneg _)).trans ?_
    rw [← exp_nat_mul,← exp_add,exp_le_one_iff]
    push_cast
    linarith
  · intro i q
    dsimp
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (h.failure i q) (sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 3)).trans ?_
    rw [← exp_nat_mul,← exp_add]
    push_cast
    have t := mul_le_mul_of_nonneg_left (h.cool i q) (zero_le_one.trans h.one)
    refine (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ) ≤ 4) (exp_pos _).le).trans ?_
    rw [← exp_zero]
    exact bump (by linarith only [t,h.size (i:=i+1) q])
  · intro i q
    dsimp
    rw [← exp_add]
    exact bump (by linarith only [h.window i q,h.size (i:=i+1) q,h.large (i+1) q])
  · intro i q
    dsimp
    refine (mul_le_mul_of_nonneg_right (h.delayed i q) (exp_pos _).le).trans ?_
    rw [← exp_add]
    apply le_trans _ (by norm_num : (1:ℝ) ≤ 2)
    rw [exp_le_one_iff]
    linarith only [mul_le_mul_of_nonneg_left (h.window i q) (zero_le_one.trans h.one)]


theorem relative_margin (l : Local D N) (h : Margins D N C α)
    (start : ‖D.original - D.Z 0‖ ≤ exp (-4*C*α 0) * D.T 0)
    (price : D.T N ≤ exp (2*C*α N) * ‖D.Z N‖) (p : D.Z N ≠ 0) :
    ‖D.original / D.Z N - 1‖ ≤ exp (-2*C*α N) := by
  have init : ‖D.original - D.Z 0‖ * (exponential C α).X 0 ≤ D.T 0 := by
    apply (mul_le_mul_of_nonneg_right start (exp_pos _).le).trans
    rw [mul_right_comm,← exp_add,show -4*C*α 0 + 4*C*α 0 = 0 by ring,exp_zero,one_mul]
  apply (signed_relative l (make_budget h) init price p).trans_eq
  change exp _ / exp (4*C*α N) = _
  rw [← exp_sub]
  congr 1
  ring

lemma log_ratio {A B : ℂ} {δ : ℝ} (b : B ≠ 0)
    (p : δ ≤ 1/2) (h : ‖A/B-1‖ ≤ δ) : |log ‖A‖ - log ‖B‖| ≤ 2*δ := by
  have g := (abs_norm_sub_norm_le (A/B) (1:ℂ)).trans h
  rw [norm_one,norm_div] at g
  obtain ⟨m,n⟩ := abs_le.mp g
  have t : 0 < ‖A‖/‖B‖ := by linarith only [p,m]
  have a : 0 < ‖A‖ := by
    by_contra! k
    exact t.not_ge (div_nonpos_of_nonpos_of_nonneg k (norm_nonneg _))
  have d := norm_pos_iff.mpr b
  rw [← log_div a.ne' d.ne',abs_le]
  constructor
  · have u := log_le_sub_one_of_pos (inv_pos.mpr t)
    rw [log_inv] at u
    have v : (‖A‖/‖B‖)⁻¹ ≤ 2*δ+1 := by
      rw [inv_le_iff_one_le_mul₀ t]
      have i := (abs_nonneg _).trans g
      nlinarith only [mul_le_mul_of_nonneg_right (show 1-δ ≤ ‖A‖/‖B‖ by linarith only [m])
        (show 0 ≤ 2*δ+1 by linarith only [i]),mul_le_mul_of_nonneg_left p i]
    linarith only [u,v]
  · linarith only [log_le_sub_one_of_pos t,n,(abs_nonneg _).trans g]

theorem log_margin (l : Local D N) (h : Margins D N C α)
    (start : ‖D.original - D.Z 0‖ ≤ exp (-4*C*α 0) * D.T 0)
    (price : D.T N ≤ exp (2*C*α N) * ‖D.Z N‖) (p : D.Z N ≠ 0) :
    |log ‖D.original‖ - log ‖D.Z N‖| ≤ 2 * exp (-2*C*α N) := by
  refine log_ratio p ?_ (relative_margin l h start price p)
  rw [show -2*C*α N = -(2*C*α N) by ring,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [h.size (i:=N) le_rfl,add_one_le_exp (2*C*α N)]

#print axioms relative_margin
#print axioms log_ratio
#print axioms log_margin
#print axioms bump
#print axioms Margins.size
#print axioms make_budget

end YMCS.Marked.FiniteLevel.Depth
