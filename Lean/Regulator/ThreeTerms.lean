import Counters
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
One clipped counter suffices to estimate the real scalar at physical
coupling. Its three coefficients keep the source-free value, the first
variation and the entire remainder. All numerical estimates here refer
to one ratio of successive integrals.
-/

namespace YMCS.ThreeTerms
open Counters Coefficients AddMonoidAlgebra Finset
noncomputable section

theorem log_linear {z : ℂ} (h : ‖z‖ ≤ 1/2) :
    |Real.log ‖1+z‖ - z.re| ≤ 2*‖z‖^2 := by
  have lower : 1 - ‖1+z‖ ≤ ‖z‖ := by
    simpa using norm_sub_norm_le (1:ℂ) (1+z)
  have hp : 0 < ‖1+z‖ := by linarith
  have a : 1 + z.re ≤ ‖1+z‖ := by
    simpa using (le_abs_self _).trans (Complex.abs_re_le_norm (1+z))
  have b : ‖1+z‖ ≤ 1+‖z‖ := by simpa using norm_add_le (1:ℂ) z
  have sq : ‖1+z‖^2 = 1+2*z.re+‖z‖^2 := by
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  have inv := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at inv
  have inv' := mul_le_mul_of_nonneg_right inv hp.le
  rw [sub_mul,inv_mul_cancel₀ hp.ne'] at inv'
  have t : (‖1+z‖-1)^2 ≤ ‖z‖^2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg z),abs_le]; constructor <;> linarith)
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_right _ hp
    nlinarith only [t,inv', mul_le_mul_of_nonneg_right a hp.le,
      mul_le_mul_of_nonneg_right (show 1/2 ≤ ‖1+z‖ by linarith only [h,lower]) (sq_nonneg ‖z‖)]
  · nlinarith only [sq,sq_nonneg (‖1+z‖-1),sq_nonneg ‖z‖, Real.log_le_sub_one_of_pos hp]

abbrev R := AddMonoidAlgebra ℂ (Counter 2)
abbrev one : Counter 2 := ⟨1, by decide⟩
abbrev two : Counter 2 := ⟨2, by decide⟩

abbrev weight (q : ℝ) (hq : 1 ≤ q) : Weight (Counter 2) where
  w i := q^i.val
  pos _ := pow_pos (by linarith) _
  unit := pow_zero _
  sub i j := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hq (min_le_left _ _)

theorem all : (univ : Finset (Counter 2)) = {0,one,two} := by decide

theorem decompose (x : R) :
    x = single 0 (x.coeff 0) + single one (x.coeff one) + single two (x.coeff two) := by
  ext i
  have hi := mem_univ i
  rw [all] at hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl <;>
    simp [coeff_single,show (0 : Counter 2) ≠ one by decide,
      show (0 : Counter 2) ≠ two by decide,show one ≠ two by decide,
      show one ≠ (0 : Counter 2) by decide,show two ≠ (0 : Counter 2) by decide,
      show two ≠ one by decide]

def atIndex (i : Counter 2) : R →ₗ[ℝ] ℂ where
  toFun x := x.coeff i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev base := atIndex 0
abbrev first := atIndex one
abbrev rest := atIndex two
def total : R →ₗ[ℝ] ℂ := base + first + rest

theorem total_add (x : R) : total x = base x + first x + rest x := rfl

theorem read (a b c : ℂ) :
    let x : R := single 0 a + single one b + single two c
    base x = a ∧ first x = b ∧ rest x = c ∧ total x = a+b+c := by
  simp [total_add,base,first,rest,atIndex,coeff_single,
    show (0 : Counter 2) ≠ one by decide, show (0 : Counter 2) ≠ two by decide,
    show one ≠ two by decide,show one ≠ (0 : Counter 2) by decide,
    show two ≠ (0 : Counter 2) by decide,show two ≠ one by decide]

theorem read_one :
    base 1 = 1 ∧ first 1 = 0 ∧ rest 1 = 0 ∧ total 1 = 1 := by
  simpa [one_def] using read 1 0 0

theorem multiply (x y : R) :
    base (x*y) = base x * base y ∧
    first (x*y) = first x * base y + base x * first y ∧
    total (x*y) = total x * total y := by
  rw [decompose x,decompose y]
  have h1 : one+one = two := by decide
  have h2 : one+two = two := by decide
  have h3 : two+one = two := by decide
  have h4 : two+two = two := by decide
  simp [mul_add,add_mul,single_mul_single,h1,h2,h3,h4,total_add,base,first,rest,atIndex,
    coeff_single,show (0 : Counter 2) ≠ one by decide, show (0 : Counter 2) ≠ two by decide,
    show one ≠ two by decide,show one ≠ (0 : Counter 2) by decide,
    show two ≠ (0 : Counter 2) by decide,show two ≠ one by decide]
  all_goals ring

theorem size_eq (q : ℝ) (hq : 1 ≤ q) (x : R) :
    letI := weight q hq
    ‖x‖ = ‖base x‖ + q * ‖first x‖ + q^2 * ‖rest x‖ := by
  letI := weight q hq
  rw [size,all,sum_insert (by decide),sum_insert (by decide),sum_singleton]
  change q^0 * ‖base x‖ + (q^1 * ‖first x‖ + q^2 * ‖rest x‖) = _
  ring

def slope (x : R) := first x / base x
def error (x : R) := Real.log ‖total x‖ - Real.log ‖base x‖ - (slope x).re

theorem near {q : ℝ} (hq : 1 ≤ q) (x : R)
    (small : letI := weight q hq; ‖x-1‖ ≤ 1/2) :
    base x ≠ 0 ∧ total x ≠ 0 ∧ ‖slope x‖ ≤ 1/(2*q) ∧ |error x| ≤ 1/q^2 := by
  letI := weight q hq
  have sn : ‖base x - 1‖ + q * ‖first x‖ + q^2 * ‖rest x‖ ≤ 1/2 := by
    have h := (size_eq q hq (x-1)).symm.trans_le small
    simpa only [map_sub,read_one.1,read_one.2.1,read_one.2.2.1,sub_zero] using h
  have hq0 : 0 < q := by linarith
  have low : 1 - ‖base x‖ ≤ ‖base x-1‖ := by
    simpa [norm_sub_rev (1:ℂ)] using norm_sub_norm_le (1:ℂ) (base x)
  have a : 0 ≤ q * ‖first x‖ := by positivity
  have b : 0 ≤ q^2 * ‖rest x‖ := by positivity
  have h : 0 < ‖base x‖ := by linarith
  have n : base x ≠ 0 := norm_pos_iff.mp h
  have both : 2*q*‖first x‖ + 2*q^2*‖rest x‖ ≤ ‖base x‖ := by
    linarith [norm_nonneg (base x-1)]
  have m : ‖slope x‖ ≤ 1/(2*q) := by
    rw [slope,norm_div,div_le_div_iff₀ h (by positivity)]
    linarith
  have r : ‖rest x / base x‖ ≤ 1/(2*q^2) := by
    rw [norm_div,div_le_div_iff₀ h (by positivity)]
    linarith
  let z := (first x + rest x) / base x
  have w : ‖z‖ ≤ 1/(2*q) := by
    dsimp [z]
    rw [norm_div,div_le_div_iff₀ h (by positivity)]
    have u := mul_le_mul_of_nonneg_right (show q ≤ q^2 by nlinarith) (norm_nonneg (rest x))
    linarith [mul_le_mul_of_nonneg_right (norm_add_le (first x) (rest x)) hq0.le]
  have v : ‖z‖ ≤ 1/2 := w.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have ev : total x = (1+z) * base x := by
    rw [total_add,add_mul,one_mul,div_mul_cancel₀ _ n,add_assoc]
  have nv : 1+z ≠ 0 := by
    have l : 1 - ‖1+z‖ ≤ ‖z‖ := by simpa using norm_sub_norm_le (1:ℂ) (1+z)
    exact norm_pos_iff.mp (by linarith)
  refine ⟨n,ev ▸ mul_ne_zero nv n,m,?_⟩
  have e : error x = Real.log ‖1+z‖ - z.re + (rest x / base x).re := by
    rw [error,ev,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr nv) h.ne']
    simp only [slope,z,add_div,Complex.add_re]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ 2*(1/(2*q))^2 + 1/(2*q^2) := add_le_add ((log_linear v).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) w 2) (by norm_num)))
      ((Complex.abs_re_le_norm _).trans r)
    _ = _ := by field_simp; ring

theorem add_errors {x y : R} (b : base x ≠ 0) (b' : base y ≠ 0)
    (t : total x ≠ 0) (t' : total y ≠ 0) :
    slope (x*y) = slope x + slope y ∧ error (x*y) = error x + error y := by
  obtain ⟨m,n,p⟩ := multiply x y
  have s : slope (x*y) = slope x + slope y := by
    rw [slope,n,m,slope,slope]
    field_simp
  refine ⟨s,?_⟩
  rw [error,s,p,m,norm_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr t)
    (norm_ne_zero_iff.mpr t'),Real.log_mul (norm_ne_zero_iff.mpr b)
      (norm_ne_zero_iff.mpr b'),Complex.add_re,error,error]
  ring

open scoped Ring

/-- The order of deletions is arbitrary. Only the norm bound at one
index is required. -/
theorem telescope {ι : Type*} [DecidableEq ι] (Z : Finset ι → R)
    {q : ℝ} (hq : 1 ≤ q) (empty : Z ∅ = 1)
    (hit : ∀ A, ∀ i ∈ A, IsUnit (Z (A.erase i)) ∧
      (letI := weight q hq; ‖Z A * (Z (A.erase i))⁻¹ʳ - 1‖ ≤ 1/2))
    (A : Finset ι) :
    base (Z A) ≠ 0 ∧ total (Z A) ≠ 0 ∧ ‖slope (Z A)‖ ≤ A.card/(2*q) ∧
      |error (Z A)| ≤ A.card/q^2 := by
  induction A using Finset.induction_on with
  | empty =>
    simp [empty,slope,error,read_one.1,read_one.2.1,read_one.2.2.2]
  | insert i A hi ih =>
    have u := hit (insert i A) i (mem_insert_self _ _)
    rw [erase_insert hi] at u
    let x := Z (insert i A) * (Z A)⁻¹ʳ
    have e : Z (insert i A) = x * Z A := by
      dsimp [x]
      rw [mul_assoc,Ring.inverse_mul_cancel _ u.1,mul_one]
    obtain ⟨b,t,s,f⟩ := near hq x u.2
    obtain ⟨b',t',s',f'⟩ := ih
    obtain ⟨ls,lf⟩ := add_errors b b' t t'
    rw [e,(multiply x _).1,(multiply x _).2.2,ls,lf,card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one,add_comm (A.card:ℝ),add_div,add_div]
    exact ⟨mul_ne_zero b b',mul_ne_zero t t',
      (norm_add_le _ _).trans (add_le_add s s'),(abs_add_le _ _).trans (add_le_add f f')⟩

end
end YMCS.ThreeTerms
