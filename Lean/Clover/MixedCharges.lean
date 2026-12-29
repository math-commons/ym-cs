import MixedPowers
/-!
# The mixed row condition for a countable alphabet

An ordinary exponential row on the discounted input controls the original
family on its full domain. Only the summability argument divides by the
discount. The deletion estimate below never uses that division.
-/
set_option autoImplicit false
namespace YMCS.Mixed
noncomputable section
open Vertices Finset MeasureTheory Real Monomials
variable {ι α E R : Type*} [LinearOrder ι] [NormedAddCommGroup E]
  [MeasurableSpace E] [NormedCommRing R] (V : Input ι α E R) (P : Parameters)

def fee (a : α) := discount (light P) (V.p a) (V.d a) * V.charge P a

def Row : Prop := ∀ (F : Finset α) i,
  (∑ a ∈ F with i ∈ V.S a, exp (8*(V.S a).card)*fee V P a) ≤ P.C

omit [LinearOrder ι] in
lemma fee_nn (a : α) : 0 ≤ fee V P a := by
  apply mul_nonneg _ (V.charge_nn P a)
  unfold discount
  split
  · exact (light_pos P).le
  exact zero_le_one

variable [Fintype ι]

theorem fixed (h : Row V P) : CountableRows.FamilyBound V P := by
  have s := CountableRows.rows (S := V.S)
    (fun a => ⟨_,V.incl a ⟨0,V.count a⟩⟩) (fee_nn V P) h
  have c : Summable (V.charge P) := by
    apply Summable.of_nonneg_of_le (V.charge_nn P) _ (s.div_const (light P))
    intro a
    rw [le_div_iff₀ (light_pos P),mul_comm]
    apply mul_le_mul_of_nonneg_right _ (V.charge_nn _ a)
    unfold discount
    split
    · exact le_rfl
    exact light_le P
  have ht := P.tp
  have hd := ht.trans_le P.td
  exact Summable.of_nonneg_of_le (fun _ => by positivity)
    (CountableRows.uniform V P) (c.mul_right _)

variable [BorelSpace E] [NormedAlgebra ℝ R] [MeasurableSpace R]
  [BorelSpace R] [SecondCountableTopology R] (h : Row V P)

def weight (a : α) := (4:ℝ)^(V.S a).card * fee V P a

omit [Fintype ι] [LinearOrder ι] [BorelSpace E] [NormedAlgebra ℝ R]
    [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R] in
lemma weight_nn (a : α) : 0 ≤ weight V P a :=
  mul_nonneg (by positivity) (fee_nn V P _)

lemma slot_bound (a : α) (e : ι) (x : E) {f : ℝ} (hf : 0 ≤ f)
    (g : (P.t/P.r)^V.p a * (Input.Q P x)^V.d a ≤
      discount (light P) (V.p a) (V.d a) * f) :
    4^(V.S a).card * (V.family P (fixed V P h)).factor e a (Input.Q P x) ≤
      weight V P a * f := by
  unfold Data.factor
  split
  · change 4^(V.S a).card * (P.t^V.p a * ‖V.coeff a‖ * Input.Q P x ^ V.d a) ≤ _
    have rp := P.rp
    have eq : (P.t^V.p a * ‖V.coeff a‖ * Input.Q P x ^ V.d a) =
        V.charge P a * ((P.t/P.r)^V.p a * (Input.Q P x)^V.d a) := by
      rw [Input.charge,div_pow]
      field_simp
    rw [eq,← mul_assoc]
    refine (mul_le_mul_of_nonneg_left g
      (mul_nonneg (by positivity) (V.charge_nn P a))).trans_eq ?_
    unfold weight fee
    ring
  rw [mul_zero]
  exact mul_nonneg (weight_nn V P a) hf

def test : Test (V.family P (fixed V P h)) where
  u := unitPrice P
  z := tailPrice P
  C := P.C
  v := weight V P
  hu := (unit_pos P).le
  hz := (unit_pos P).le.trans (unit_le P)
  hc := P.hc
  hv := weight_nn V P
  pos := V.pos
  tagged := by
    intro a e x j hj hp _
    have hq : 1 ≤ Input.Q P x := le_max_left _ _
    have hq0 := zero_le_one.trans hq
    have t := P.tp
    have r := P.rp
    have u := t.trans_le P.tu
    have b := unit_pos P
    have m := clip_le P ((V.family P (fixed V P h)).top x)
    exact slot_bound V P h a e x (f := ((P.t/P.u*unitPrice P*Input.Q P x)^j*Input.Q P x^2))
      (by positivity) (tagged_power (V.extra a) hj hp hq (by positivity)
        (by positivity) (light_pos P).le (light_le P) (m.trans (tail_le P)) (match_gain P).le)
  capped := by
    intro a e x
    have z := (unit_pos P).trans_le (unit_le P)
    have t := P.tp
    have r := P.rp
    have low := (match_gain P).le.trans
      (mul_le_mul_of_nonneg_left (gain_le P) (light_pos P).le)
    exact slot_bound V P h a e x (f := tailPrice P*Input.Q P x^2) (by positivity)
      (capped_power (V.extra a) (V.pos a) (le_max_left _ _) (by positivity)
        (clip_le P ((V.family P (fixed V P h)).top x)) (tail_le P) low)
  unit := by
    rintro _ ⟨x,rfl⟩
    exact le_max_left _ _
  size := by
    have hc := zero_lt_one.trans_le P.hc
    unfold unitPrice
    field_simp
    norm_num
  max := by
    have hc := zero_lt_one.trans_le P.hc
    unfold tailPrice
    field_simp
    norm_num
  rows := fun F i => (sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_right (Input.card_weight (V.S a).card).2 (fee_nn V P a)).trans (h F i)
  roots := by
    intro F i
    refine (sum_le_sum fun a _ => ?_).trans (h F i)
    change ((V.S a).card:ℝ)*((4:ℝ)^(V.S a).card * fee V P a) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Input.card_weight _).1 (fee_nn V P a)

#print axioms fixed
#print axioms test
end
end YMCS.Mixed
