import StripProbability
/-! An ordered countable strip matrix. In P(c,b), b labels the initial state and c the intermediate state. Width h and separation s are distinct. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

open scoped ComplexConjugate
abbrev MatrixEntries := ℕ × ℕ → ℂ

variable {P : MatrixEntries} {q E : ℕ → ℝ} {h v : ℝ}

def column (P : MatrixEntries) (E : ℕ → ℝ) (s : ℝ) (b : ℕ) :=
  ∑' j, exp (-s*E j) * ‖P (j,b)‖^2

def gram (P : MatrixEntries) (E : ℕ → ℝ) (s : ℝ) (i : ℕ × ℕ) :=
  ∑' j, (exp (-s*E j) : ℂ) * (conj (P (j,i.1)) * P (j,i.2))

def amplitude (P : MatrixEntries) (q E : ℕ → ℝ) (h : ℝ) (i : ℕ × ℕ) :=
  q i.1 * exp (2*h*E i.1) * ‖P (i.2,i.1)‖^2

def four (P : MatrixEntries) (q E : ℕ → ℝ) (h s v : ℝ) (i : ℕ × ℕ) :=
  q i.1 * exp ((2*(2*h+s)+v)*E i.1 - v*E i.2) * ‖gram P E s (i.2,i.1)‖^2

def Columns (P : MatrixEntries) := ∀ b, Summable (fun j => ‖P (j,b)‖^2)

lemma gram_summable (p : Columns P) (e : ∀ i, 0 ≤ E i) (l : 0 ≤ s) (i : ℕ × ℕ) :
    Summable (fun j => (exp (-s*E j) : ℂ) * (conj (P (j,i.1)) * P (j,i.2))) := by
  apply Summable.of_norm_bounded ((p i.1).add (p i.2))
  intro j
  simp only [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _)]
  have f := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr l) (e j))
  exact (mul_le_of_le_one_left (by positivity) f).trans
    (by nlinarith [sq_nonneg (‖P (j,i.1)‖-‖P (j,i.2)‖)])

lemma gram_diag (P : MatrixEntries) (E : ℕ → ℝ) (s : ℝ) (b : ℕ) :
    gram P E s (b,b) = (column P E s b : ℂ) := by
  simp only [gram,column,Complex.ofReal_tsum,Complex.ofReal_mul,← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self]

lemma amp_nn (p : ∀ b, 0 ≤ q b) (i : ℕ × ℕ) :
    0 ≤ amplitude P q E h i :=
  mul_nonneg (mul_nonneg (p _) (exp_pos _).le) (sq_nonneg _)

lemma four_nn (p : ∀ b, 0 ≤ q b) (i : ℕ × ℕ) :
    0 ≤ four P q E h s v i :=
  mul_nonneg (mul_nonneg (p _) (exp_pos _).le) (sq_nonneg _)

lemma term_eq (P : MatrixEntries) (q E : ℕ → ℝ) (h s : ℝ) (b j : ℕ) :
    term (amplitude P q E h) E s (b,j) =
      q b * exp ((2*h+s)*E b) * (exp (-s*E j) * ‖P (j,b)‖^2) := by
  unfold term amplitude
  dsimp only
  rw [show -s*(E j-E b) = s*E b + -s*E j by ring,
    add_mul,exp_add,exp_add]
  ring

lemma row_eq (P : MatrixEntries) (q E : ℕ → ℝ) (h s : ℝ) (b : ℕ) :
    row (amplitude P q E h) E s b = q b * exp ((2*h+s)*E b) * column P E s b := by
  simp only [row,term_eq,column,tsum_mul_left]

lemma square_diag (P : MatrixEntries) (q E : ℕ → ℝ) (h s v : ℝ) (b : ℕ) :
    row (amplitude P q E h) E s b ^ 2 = q b * four P q E h s v (b,b) := by
  rw [row_eq,four]
  dsimp only
  rw [gram_diag,Complex.norm_real,Real.norm_eq_abs,sq_abs,show
    (2*(2*h+s)+v)*E b-v*E b = (2*h+s)*E b + (2*h+s)*E b by ring,exp_add]
  ring

end Strip

end Exterior
end YMCS.Five
end
