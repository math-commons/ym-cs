import PairDistance

/-!
# Transfer polynomial and its norm on the generating words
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

variable {v : ℕ → E}

def select (A : CommonTime.Flow E) (s : ℝ≥0) (a : ℝ) :=
  Complex.ofReal (2-a^2) • (1:E →L[ℂ] E) + (↑(2*a):ℂ) • A.T s - A.T (s+s)

lemma selection (A : CommonTime.Flow E) (s : ℝ≥0) (a : ℝ) (x : E) :
    select A s a x = Complex.ofReal (2-a^2) • x + (↑(2*a):ℂ) • A.T s x - A.T (s+s) x := rfl

lemma symm (A : CommonTime.Flow E) (s : ℝ≥0) (a : ℝ) : Symmetric (select A s a) := by
  intro x y
  simp only [selection,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    inner_smul_left,inner_smul_right,Complex.conj_ofReal,A.symm]

lemma select_form (A : CommonTime.Flow E) (s : ℝ≥0) (a : ℝ) (x : E) :
    (⟪x,select A s a x⟫_ℂ).re = 2*‖x‖^2 - ‖deviation A s a x‖^2 := by
  rw [distance_formula]
  simp only [form,selection,inner_sub_right,inner_add_right,inner_smul_right,
    Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  rw [show (⟪x,x⟫_ℂ).re = ‖x‖^2 from gram_self (fun _ => x) 0]
  ring

lemma select_column (A : CommonTime.Flow E) (s : ℝ≥0) (a : ℝ) (x y : E) :
    peak a (column A s x y) = column A s x (select A s a y) := by
  funext i
  have b : (i+1+1) • s = i • s+(s+s) := by rw [add_smul,add_smul,one_smul,add_assoc]
  have c : (i+1) • s = i • s+s := by rw [add_smul,one_smul]
  simp only [peak,column,b,c,A.law,selection,map_sub,map_add,map_smul,
    inner_sub_right,inner_add_right,inner_smul_right,Complex.sub_re,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,smul_eq_mul]

lemma column_power (A : CommonTime.Flow E) (s : ℝ≥0) (a : ℝ) (x y : E) (n : ℕ) :
    (peak a)^[n] (column A s x y) = column A s x ((select A s a ^ n) y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,select_column,pow_succ']
    rfl

lemma select_sq (A : CommonTime.Flow E) (s : ℝ≥0) (a : ℝ) (x : E) (n : ℕ) :
    (peak a)^[n+n] (column A s x x) 0 = ‖(select A s a ^ n) x‖^2 := by
  rw [column_power,column,zero_smul,A.start,pow_add]
  let R := select A s a
  change (⟪x,(R^n) ((R^n) x)⟫_ℂ).re = _
  rw [← (symm A s a).move]
  exact gram_self (fun _ => (R^n) x) 0

theorem controls (w : Realized K (column A s x x) v y) (b : Exclusion K a₀ δ)
    (p : 0 ≤ δ) (j : δ ≤ 1) : Controlled (select A s a₀) (factor δ) x := by
  have t := factor_nn p j
  refine ⟨√‖v 0‖,sqrt_nonneg _,fun n => ?_⟩
  have g := Exclusion.estimate w b p j (n+n)
  rw [select_sq,abs_of_nonneg (sq_nonneg _),pow_add,← sq] at g
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (norm_nonneg _)]
  exact g

#print axioms selection
#print axioms symm
#print axioms select_form
#print axioms select_column
#print axioms column_power
#print axioms select_sq
#print axioms controls

end YMCS.Marked.InfiniteBox.SpectralPair
