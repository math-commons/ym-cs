import Conditioned
import ArrayLog

/-!
# Finite alphabets of the actual high monomials

The foreground coefficient carries background, support-diameter and
label weights. The auxiliary indices belong to S, not to the list of
triple slots. Truncation outside the physical ball makes every factor
globally bounded without changing the conditioned integral.
-/

namespace YMCS.Vertices

open Finset MeasureTheory Real Monomials Majorant
noncomputable section

structure Input (ι α E R : Type*) [NormedAddCommGroup E] [MeasurableSpace E]
    [NormedCommRing R] where
  S : α → Finset ι
  p : α → ℕ
  pos : ∀ a, 1 ≤ p a
  d : α → ℕ
  extra : ∀ a, d a = p a ∨ d a = p a + 2
  loc : ∀ a, Fin (d a) → ι
  incl : ∀ a j, loc a j ∈ S a
  coord : ∀ a, Fin (d a) → E → ℝ
  meas : ∀ a j, Measurable (coord a j)
  odd : ∀ a j x, coord a j (-x) = - coord a j x
  unit : ∀ a j x, ‖coord a j x‖ ≤ ‖x‖
  coeff : α → R

structure Parameters where
  t : ℝ
  r : ℝ
  u : ℝ
  δ : ℝ
  C : ℝ
  tp : 0 < t
  rp : 0 < r
  tu : t ≤ u
  td : t ≤ δ
  hc : 1 ≤ C
  tiny : C*u/r ≤ 1/1048576
  ball : C*δ/r ≤ 1/4

namespace Input
variable {ι α E R : Type*} [LinearOrder ι] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [NormedCommRing R] (V : Input ι α E R) (P : Parameters)

def charge (a : α) : ℝ := ‖V.coeff a‖ * P.r^(V.p a)

def Row [Fintype α] : Prop :=
  ∀ x, (∑ a : α with x ∈ V.S a, exp (8*(V.S a).card)*V.charge P a) ≤ P.C

def clip (x : E) : E :=
  if ‖x‖ ≤ P.δ/P.t then x else 0

def Q (x : E) := max 1 ‖clip P x‖

def term [NormedAlgebra ℝ R] (X : ι → E) (a : α) :=
  (P.t^(V.p a) * ∏ j, V.coord a j (clip P (X (V.loc a j)))) • V.coeff a

omit [LinearOrder ι] [BorelSpace E] in
theorem count (a : α) : 1 ≤ V.d a := by
  have hh := V.extra a
  have h := V.pos a
  omega

omit [MeasurableSpace E] [BorelSpace E] in
theorem clip_neg (x : E) : clip P (-x) = -clip P x := by
  unfold clip
  rw [norm_neg]
  split <;> simp

theorem clip_meas : Measurable (clip (E := E) P) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const

variable [NormedAlgebra ℝ R]

omit [LinearOrder ι] [BorelSpace E] in
theorem term_odd (a : α) (ha : V.p a = 1) (X : ι → E) :
    V.term P (-X) a = -V.term P X a := by
  unfold term
  simp only [Pi.neg_apply,clip_neg,V.odd,prod_neg,card_univ,Fintype.card_fin]
  have sign : (-1:ℝ)^V.d a = -1 := by
    rcases V.extra a with h|h <;> norm_num [h,ha]
  rw [sign,neg_one_mul,mul_neg,neg_smul]

omit [LinearOrder ι] [BorelSpace E] in
lemma term_bound (a : α) (X : ι → E) :
    ‖V.term P X a‖ ≤ (P.t^V.p a * ‖V.coeff a‖) * ∏ j, Q P (X (V.loc a j)) := by
  rw [term,norm_smul,norm_mul,Real.norm_of_nonneg (pow_nonneg P.tp.le _),
    mul_right_comm]
  refine mul_le_mul_of_nonneg_left ((Finset.norm_prod_le _ _).trans ?_) (by
    have := P.tp
    positivity)
  exact prod_le_prod (fun _ _ => norm_nonneg _)
    (fun j _ => (V.unit a j _).trans (le_max_right _ _))

variable [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R]

def family (summed : Summable (fun a => (P.t^V.p a * ‖V.coeff a‖) * (P.δ/P.t)^V.d a)) :
    Data ι α E R where
  S := V.S
  H := fun a => univ.image (V.loc a)
  sub := by
    intro a i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact V.incl a j
  some := fun a =>
    ⟨_,mem_image_of_mem (V.loc a) (mem_univ (⟨0,V.count a⟩ : Fin (V.d a)))⟩
  Q := Q P
  measQ := measurable_const.max (clip_meas P).norm
  Qnn := fun _ => zero_le_one.trans (le_max_left _ _)
  B := P.δ/P.t
  Bnn := div_nonneg (P.tp.le.trans P.td) P.tp.le
  top := by
    intro x
    have h1 : 1 ≤ P.δ/P.t := (le_div_iff₀ P.tp).mpr (by simpa using P.td)
    apply max_le h1
    unfold clip
    split
    · assumption
    · rw [norm_zero]; exact zero_le_one.trans h1
  d := V.d
  slot := V.loc
  mem := fun a j => mem_image_of_mem (V.loc a) (mem_univ j)
  C := fun a => P.t^V.p a * ‖V.coeff a‖
  Cnn := fun a => mul_nonneg (pow_nonneg P.tp.le _) (norm_nonneg _)
  abs := summed
  term := fun a X => V.term P X a
  meas := by
    intro a
    exact (measurable_const.mul (univ.measurable_prod fun j _ =>
      (V.meas a j).comp ((clip_meas P).comp (measurable_pi_apply (V.loc a j))))).smul
        measurable_const
  dep := by
    intro a X Y eq
    unfold term
    congr 2
    exact prod_congr rfl fun j _ => by rw [eq _ (V.incl a j)]
  bound := V.term_bound P
  degree := V.p
  s := P.t/P.u
  pos := div_pos P.tp (P.tp.trans_le P.tu)
  small := (div_le_one (P.tp.trans_le P.tu)).mpr P.tu

def data [Fintype α] : Data ι α E R := V.family P (hasSum_fintype _).summable

theorem card_weight (n : ℕ) :
    (n : ℝ) * 4^n ≤ exp (8*(n : ℝ)) ∧ (4:ℝ)^n ≤ exp (8*(n : ℝ)) := by
  have a : (n:ℝ) ≤ exp n := by linarith [add_one_le_exp (n:ℝ)]
  have b : (4:ℝ)^n ≤ exp (7*n) := by
    rw [mul_comm, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (7:ℝ)]) n
  rw [show 8*(n:ℝ) = n+7*(n:ℝ) by ring,exp_add]
  exact ⟨mul_le_mul a b (by positivity) (exp_pos _).le,
    b.trans (le_mul_of_one_le_left (exp_pos _).le (one_le_exp (by positivity)))⟩

omit [LinearOrder ι] [BorelSpace E] [NormedAlgebra ℝ R] [MeasurableSpace R]
    [BorelSpace R] [SecondCountableTopology R] in
lemma charge_nn (a : α) : 0 ≤ V.charge P a :=
  mul_nonneg (norm_nonneg _) (pow_nonneg P.rp.le _)

omit [BorelSpace E] [NormedAlgebra ℝ R] [MeasurableSpace R]
    [BorelSpace R] [SecondCountableTopology R] in
lemma smaller [Fintype α] (row : V.Row P) (F : Finset α) (x : ι) {f : α → ℝ}
    (le : ∀ a, f a ≤ exp (8*(V.S a).card)*V.charge P a) :
    (∑ a ∈ F with x ∈ V.S a, f a) ≤ P.C :=
  (sum_le_sum (fun a _ => le a)).trans
    ((sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter (fun a => x ∈ V.S a) (subset_univ F))
      (fun a _ _ => mul_nonneg (exp_pos _).le (V.charge_nn _ a))).trans (row x))

def familyTest (summed : Summable (fun a => (P.t^V.p a * ‖V.coeff a‖) * (P.δ/P.t)^V.d a))
    (h : ∀ (F : Finset α) i,
      (∑ a ∈ F with i ∈ V.S a, exp (8*(V.S a).card)*V.charge P a) ≤ P.C) :
    Test (V.family P summed) where
  u := P.u/P.r
  z := P.δ/P.r
  C := P.C
  v := fun a => (4:ℝ)^(V.S a).card * V.charge P a
  hu := div_nonneg (P.tp.le.trans P.tu) P.rp.le
  hz := div_nonneg (P.tp.le.trans P.td) P.rp.le
  hc := P.hc
  hv := fun a => mul_nonneg (by positivity) (V.charge_nn _ a)
  cap := by
    change P.t/P.u * (P.u/P.r) * (P.δ/P.t) ≤ P.δ/P.r
    have hr := P.rp
    have ht := P.tp
    have hu := ht.trans_le P.tu
    exact le_of_eq (by field_simp)
  slot := by intro a; change V.d a ≤ V.p a + 2; have := V.extra a; omega
  pos := V.pos
  bound := by
    intro a
    change 4^(V.S a).card * (P.t^V.p a * ‖V.coeff a‖) ≤
      4^(V.S a).card * V.charge P a * (P.t/P.u*(P.u/P.r))^(V.p a)
    have hr := P.rp
    have hu := P.tp.trans_le P.tu
    rw [show P.t/P.u*(P.u/P.r) = P.t/P.r by field_simp, div_pow,charge]
    exact le_of_eq (by field_simp)
  unit := by
    intro q hq
    obtain ⟨x,rfl⟩ := hq
    exact le_max_left _ _
  size := by rw [← mul_div_assoc]; exact P.tiny.trans (by norm_num)
  max := by rw [← mul_div_assoc]; exact P.ball
  rows := fun F e => (sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_right (card_weight (V.S a).card).2 (V.charge_nn _ a)).trans (h F e)
  roots := by
    intro F e
    refine (sum_le_sum fun a _ => ?_).trans (h F e)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (card_weight _).1 (V.charge_nn _ a)

variable [Fintype α]

def test (h : V.Row P) : Test (V.data P) :=
  V.familyTest P (hasSum_fintype _).summable
    (fun F e => V.smaller P h F e fun _ => le_rfl)

open scoped Ring

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
    [NormOneClass R] [NormedAlgebra ℚ R] [CompleteSpace R]

def weight (A : Finset ι) (X : ι → E) :=
  ∑ a, if V.S a ⊆ A then V.term P X a else 0

def high (μ : Measure E) (A : Finset ι) :=
  ∫ X, NormedSpace.exp (V.weight P A X) ∂Conditioned.product μ (P.δ/P.t)

theorem ratio (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (row : V.Row P) {A : Finset ι} {x : ι} (hx : x ∈ A) :
    let I := V.high P μ A
    let J := V.high P μ (A.erase x)
    let z := I*J⁻¹ʳ - 1
    IsUnit I ∧ IsUnit J ∧
      Summable (fun n : ℕ => ‖z^(n+1)‖ / (n+1 : ℝ)) ∧
      ∑' n : ℕ, ‖z^(n+1)‖ / (n+1 : ℝ) ≤ (P.t/P.u)^2 := by
  classical
  have same : ∀ y ∈ Metric.closedBall (0:E) (P.δ/P.t),
      (V.data P).Q y = max 1 ‖y‖ := by
    intro y hy
    change Q P y = _
    rw [Q, clip,if_pos (by simpa [Metric.mem_closedBall] using hy)]
  have sym (y : E) : (V.data P).Q (-y) = (V.data P).Q y := by
    change Q P (-y) = Q P y
    rw [Q,Q,clip_neg,norm_neg]
  have sz : (V.test P row).C * (V.test P row).u ≤ 1/1048576 := by
    change P.C * (P.u/P.r) ≤ _
    rw [← mul_div_assoc]
    exact P.tiny
  have claim := Conditioned.physical μ (V.data P) (r := P.δ/P.t)
    (div_pos (P.tp.trans_le P.td) P.tp) dim same sym (V.term_odd P)
    (V.test P row) sz hx
  have eq (B : Finset ι) (Y : ι → E) : (V.data P).sum B Y = V.weight P B Y := by
    rw [Data.sum,tsum_fintype]
    rfl
  simp only [eq] at claim
  exact claim

end Input

open Coefficients Counters ArrayLog NormedSpace
attribute [local instance] ArrayLog.meas ArrayLog.borelSpace
open scoped Ring

variable {ι α E K : Type*} [LinearOrder ι] [Fintype ι] [Fintype α]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype K] [DecidableEq K]
  {d : ℕ} [Weight (K → Counter d)]

theorem coefficients (V : Input ι α E (AddMonoidAlgebra ℂ (K → Counter d)))
    (P : Parameters) (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (row : V.Row P) {A : Finset ι} {x : ι} (hx : x ∈ A)
    (T : Finset (K → ℕ)) (capacity : ∀ m ∈ T, ∀ i, m i < d) :
    let I := V.high P μ A
    let J := V.high P μ (A.erase x)
    let z := I*J⁻¹ʳ - 1
    IsUnit I ∧ IsUnit J ∧
      ∑ m ∈ T, Weight.w (record d m) * ‖(series z).coeff (record d m)‖ ≤ (P.t/P.u)^2 := by
  obtain ⟨a,b,c,e⟩ := V.ratio P μ dim row hx
  exact ⟨a,b,(selected T capacity _).trans (absolute c e)⟩

end
end YMCS.Vertices
