import StripMajorant
set_option autoImplicit false
open Matrix Real Finset
open scoped ComplexOrder ComplexConjugate Classical
namespace YMCS.StripPrice
noncomputable section
namespace Cut
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Unnormalized alternating word, with 2*j copies. -/
def sewn (A : Mat I) (j : ℕ) := ((Aᴴ * A)^j).trace.re

def modes (A : Mat I) : Frame (Aᴴ * A) :=
  frame (posSemidef_conjTranspose_mul_self _)

lemma sewn_eq (A : Mat I) (j : ℕ) :
    sewn A j = ∑ i, (modes A).e i ^ j := by
  rw [sewn,(modes A).trace,Complex.ofReal_re]

lemma sewn_pos {A : Mat I} (p : A ≠ 0) (j : ℕ) : 0 < sewn A j := by
  rw [sewn_eq]
  have a : ∃ i, (modes A).e i ≠ 0 := by
    by_contra! e
    have b := (modes A).split
    rw [show (modes A).e = 0 from funext e] at b
    apply p
    apply conjTranspose_mul_self_eq_zero.mp
    simpa [diag] using b
  obtain ⟨i,h⟩ := a
  have g := (modes A).nn
  exact sum_pos' (fun i _ => pow_nonneg (g i) _) ⟨i,mem_univ _,
    pow_pos (lt_of_le_of_ne (g i) (Ne.symm h)) _⟩

lemma sewn_norm {A : Mat I} {s : ℝ} {j : ℕ} (a : 0 < sewn A j)
    (hj : 0 < j) (es : s = 2*j) :
    NormAt ((modes A).logs (1/2)) s (log (sewn A j) / s) := by
  have sp : 0 < s := es ▸ by positivity
  apply (modes A).norm hj (by rw [es]; ring)
  rw [mul_div_cancel₀ _ sp.ne',exp_log a,(modes A).trace,sewn_eq]

lemma exists_gap {s : ℝ} {R : ℕ} (r : 0 < R) (h : 2 ≤ s)
    (p : ∃ n : ℕ, s*R=n) :
    ∃ j : ℕ, 0 < j ∧ (s-1)*R=j := by
  obtain ⟨n,e⟩ := p
  have b : R < n := by
    have a : (R:ℝ) < (n:ℝ) := by rw [← e]; nlinarith [(show (0:ℝ) < R by positivity)]
    exact_mod_cast a
  exact ⟨n-R,by omega,by rw [sub_mul,e,one_mul,Nat.cast_sub b.le]⟩

end Cut
end
end YMCS.StripPrice
