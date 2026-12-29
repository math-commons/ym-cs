import EnergyPowers

/-!
# The two-copy estimate implies a lower bound at twice the time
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

def column (A : CommonTime.Flow E) (s : ℝ≥0) (x y : E) (n : ℕ) :=
  (⟪x,A.T (n • s) y⟫_ℂ).re

def remainder (A : CommonTime.Flow E) (s : ℝ≥0) := (1 : E →L[ℂ] E) - A.T (s+s)

def Lower (A : CommonTime.Flow E) (s : ℝ≥0) (c : ℝ) :=
  ∀ x : E, c*‖x‖^2 ≤ (⟪x,A.T s x⟫_ℂ).re

lemma rem_symm (A : CommonTime.Flow E) (s : ℝ≥0) : Symmetric (remainder A s) := by
  intro x y
  change ⟪x-A.T (s+s) x,y⟫_ℂ = ⟪x,y-A.T (s+s) y⟫_ℂ
  rw [inner_sub_left,inner_sub_right,A.symm]

lemma rem_diff (A : CommonTime.Flow E) (s : ℝ≥0) (x y : E) :
    diff (column A s x y) = column A s x (remainder A s y) := by
  funext n
  simp only [diff,column]
  rw [add_smul,two_smul,A.law]
  change _ = (⟪x,A.T (n • s) (y-A.T (s+s) y)⟫_ℂ).re
  rw [map_sub,inner_sub_right,Complex.sub_re]

lemma column_iterate (A : CommonTime.Flow E) (s : ℝ≥0) (x y : E) (n : ℕ) :
    diff^[n] (column A s x y) = column A s x ((remainder A s ^ n) y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,rem_diff,pow_succ']
    rfl

lemma Symmetric.move (h : Symmetric R) (n : ℕ) (x y : E) :
    ⟪(R^n) x,y⟫_ℂ = ⟪x,(R^n) y⟫_ℂ := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    change ⟪R ((R^n) x),y⟫_ℂ = ⟪x,R ((R^n) y)⟫_ℂ
    rw [h,ih,show (R^n) (R y) = R ((R^n) y) from
      congrArg (fun z : E →L[ℂ] E => z y) ((pow_succ R n).symm.trans (pow_succ' R n))]

lemma rem_sq (A : CommonTime.Flow E) (s : ℝ≥0) (x : E) (n : ℕ) :
    diff^[n+n] (column A s x x) 0 = ‖(remainder A s ^ n) x‖^2 := by
  rw [column_iterate,column,zero_smul,A.start,pow_add]
  let R := remainder A s
  change (⟪x,(R^n) ((R^n) x)⟫_ℂ).re = _
  rw [← (rem_symm A s).move]
  exact gram_self (fun _ => (R^n) x) 0

def PairMoments (A : CommonTime.Flow E) (s : ℝ≥0) (c : ℝ) (x : E) :=
  ∃ (K : Table) (v : ℕ → E) (y : E),
    Realized K (column A s x x) v y ∧ Admissible c K

theorem PairMoments.powers (h : PairMoments A s c x) (e : c ≤ 1) :
    Controlled (remainder A s) (1-c) x := by
  obtain ⟨K,v,y,j,b⟩ := h
  have z := sub_nonneg.mpr e
  refine ⟨√‖v 0‖,sqrt_nonneg _,fun n => ?_⟩
  have a := j.estimate b e (n+n)
  rw [rem_sq,abs_of_nonneg (sq_nonneg _),pow_add,← sq] at a
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (norm_nonneg _)]
  exact a

theorem double_time (a : Realizes l φ) (e : c ≤ 1) (h : ∀ x, PairMoments A s c (φ x)) :
    Lower A (s+s) c := by
  intro x
  have i := Controlled.all (fun y => (h y).powers e) (rem_symm A s) (sub_nonneg.mpr e) a x
  have b := (Complex.re_le_norm ⟪x,remainder A s x⟫_ℂ).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left i (norm_nonneg _)))
  change (⟪x,x-A.T (s+s) x⟫_ℂ).re ≤ _ at b
  rw [inner_sub_right,Complex.sub_re,show (⟪x,x⟫_ℂ).re = ‖x‖^2 from gram_self (fun _ => x) 0] at b
  linarith only [b]

#print axioms rem_symm
#print axioms rem_diff
#print axioms column_iterate
#print axioms Symmetric.move
#print axioms rem_sq
#print axioms PairMoments.powers
#print axioms double_time

end YMCS.Marked.InfiniteBox.Doubling
