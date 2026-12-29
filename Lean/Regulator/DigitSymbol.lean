import TreeQuotient
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
open Finset
namespace YMCS.TreeQuotient
noncomputable section
variable {X Y I : Type*} [AddCommGroup X] [AddCommGroup Y]

/-! The character of the actual straight segment times the characteristic
function of four independent signed offset vectors. No division by a
frequency, so the formula also applies to zero and to Nyquist modes. -/

structure Wave (X : Type*) [AddCommGroup X] where
  χ : X → ℂ
  zero : χ 0 = 1
  add : ∀ x y, χ (x+y) = χ x * χ y

namespace Wave
variable (P : Wave X)

lemma power (x : X) (n : ℕ) : P.χ (n • x) = P.χ x ^ n := by
  induction n with
  | zero => simp [P.zero]
  | succ n h => rw [succ_nsmul,P.add,h,pow_succ]

def R (n : ℕ) (x : X) : ℂ := (∑ k : Fin n, P.χ x ^ k.val) / (n:ℂ)

def field (a : I → ℂ) : Field X I := fun x i => P.χ x * a i

lemma line (d : I → X) (a : I → ℂ) (x : X) (i : I) (n : ℕ) :
    path d (P.field a) x (segment i n) =
      P.χ x * a i * ∑ k : Fin n, P.χ (d i) ^ k.val := by
  induction n generalizing x with
  | zero => simp [segment,path]
  | succ n ih =>
    rw [show segment i (n+1) = (i,false) :: segment i n by
        simp [segment,List.replicate_succ],path,ih,Fin.sum_univ_succ]
    simp only [signed,edge,field,Bool.false_eq_true,if_false,P.add,Fin.val_zero,
      pow_zero,Fin.val_succ,pow_succ,← sum_mul]
    ring

lemma segment_R (d : I → X) (a : I → ℂ) (x : X) (i : I) {n : ℕ} (hn : 0 < n) :
    path d (P.field a) x (segment i n) = P.χ x * a i * (n * P.R n (d i)) := by
  have e : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [P.line,R,mul_div_cancel₀ _ e]

variable [Fintype I] [DecidableEq I] {n : ℕ}
abbrev Digit (I : Type*) (n : ℕ) := I → Fin n
abbrev Four (I : Type*) (n : ℕ) :=
  Digit I n × Digit I n × Digit I n × Digit I n

def vec (d : I → X) (r : Digit I n) := ∑ i, (r i).val • d i

def four (d : I → X) (r : Four I n) :=
  vec d r.1 + vec d r.2.1 + vec (-d) r.2.2.1 + vec (-d) r.2.2.2

omit [Fintype I] in
lemma factor (f : I → X) (T : Finset I) :
    P.χ (∑ i ∈ T, f i) = ∏ i ∈ T, P.χ (f i) := by
  induction T using Finset.induction_on with
  | empty => simp [P.zero]
  | @insert i T hi ih => rw [sum_insert hi,prod_insert hi,P.add,ih]

lemma digit_sum (d : I → X) (m : ℕ) :
    ∑ r : Digit I m, P.χ (vec d r) = ∏ i, ∑ k : Fin m, P.χ (d i) ^ k.val := by
  rw [Fintype.prod_sum]
  simp only [vec,P.factor,P.power]

lemma digit_mean (d : I → X) (m : ℕ) :
    (∑ r : Digit I m, P.χ (vec d r)) / (Fintype.card (Digit I m) : ℂ) =
    ∏ i, P.R m (d i) := by
  simp only [P.digit_sum,R,prod_div_distrib,prod_const,card_univ,Digit,
    Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]

lemma four_sum (d : I → X) (m : ℕ) :
    ∑ r : Four I m, P.χ (four d r) =
      (∑ r : Digit I m, P.χ (vec d r))^2 *
      (∑ r : Digit I m, P.χ (vec (-d) r))^2 := by
  simp only [Four,Fintype.sum_prod_type,four,P.add,← mul_sum,← sum_mul]
  ring

def A (m : ℕ) (d : I → X) := (∏ i, P.R m (d i) * P.R m (-(d i)))^2

lemma four_mean (d : I → X) (m : ℕ) :
    ∑ r : Four I m, (Fintype.card (Four I m) : ℂ)⁻¹ * P.χ (four d r) = P.A m d := by
  rw [← mul_sum,P.four_sum,A,prod_mul_distrib,← P.digit_mean]
  have e : (∏ i, P.R m (-(d i))) =
      (∑ r : Digit I m, P.χ (vec (-d) r)) / (Fintype.card (Digit I m) : ℂ) :=
    (P.digit_mean (-d) m).symm
  rw [e]
  simp only [Four,Fintype.card_prod,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
  ring

/-- In physical link angles. Multiplication by the two normalizing
factors from the unitary Fourier transform and the coupling is separate. -/
theorem straight_symbol (G : Grid X Y I (Four I n)) (h : G.l = n) (hn : 0 < n)
    (off : ∀ r, offset G.d (G.walks r) = four G.d r)
    (wt : ∀ r, G.w r = (Fintype.card (Four I n) : ℂ)⁻¹)
    (a : I → ℂ) (y : Y) (i : I) :
    G.straight (P.field a) y i =
      P.χ (G.corner y) * a i * (n * P.R n (G.d i)) * P.A n G.d := by
  rw [Grid.straight,← P.four_mean,mul_sum]
  refine sum_congr rfl ?_
  intro r _
  rw [h,P.segment_R _ _ _ _ hn,off,P.add,wt]
  ring

theorem full_symbol (G : Grid X Y I (Four I n)) (h : G.l = n) (hn : 0 < n)
    (off : ∀ r, offset G.d (G.walks r) = four G.d r)
    (wt : ∀ r, G.w r = (Fintype.card (Four I n) : ℂ)⁻¹)
    (a : I → ℂ) :
    G.full (P.field a) =
      (fun y i => P.χ (G.corner y) * a i * (n * P.R n (G.d i)) * P.A n G.d)
        - grad G.D (G.leg (P.field a)) := by
  rw [G.detour]
  exact congrArg (fun p => p - grad G.D (G.leg (P.field a)))
    (funext fun y => funext (P.straight_symbol G h hn off wt a y))

end Wave
end
end YMCS.TreeQuotient
