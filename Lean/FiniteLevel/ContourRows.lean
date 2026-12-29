import Majorant
/-!
# A weak quadratic interaction admits a small list envelope for arbitrarily large balls
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour

open MeasureTheory OrderedExp CountWords Monomials Majorant

variable {ι α E R : Type*} [LinearOrder ι] [MeasurableSpace E]
    [MeasurableSpace R] [NormedCommRing R] (D : Data ι α E R)

structure Test where
  u : ℝ
  z : ℝ
  C : ℝ
  v : α → ℝ
  hu : 0 ≤ u
  hz : 0 ≤ z
  hc : 1 ≤ C
  hv : ∀ a, 0 ≤ v a
  slot : ∀ a, D.d a ≤ 2
  tag : ∀ a, D.degree a = 2
  bound : ∀ a, 4^(D.S a).card * D.C a ≤ v a * (D.s^2*u)
  unit : ∀ q, q ∈ Set.range D.Q → 1 ≤ q
  rel : u ≤ z
  size : C*u ≤ (2 : ℝ)⁻¹
  max : C*z ≤ 1/4
  rows : ∀ F : Finset α, ∀ e, (∑ a ∈ F with e ∈ D.S a, v a) ≤ C
  roots : ∀ F : Finset α, ∀ x,
    (∑ a ∈ F with x ∈ D.S a, ((D.S a).card : ℝ)*v a) ≤ C

variable {D} (T : Test D)

include T in
lemma quadratic (a : α) (e : ι) (x : E) :
    4^(D.S a).card * D.factor e a (D.Q x) ≤
      T.v a * (D.s^2*T.u*D.Q x^2) := by
  unfold Data.factor
  split
  · rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul (T.bound a) (pow_le_pow_right₀ (T.unit _ ⟨x,rfl⟩) (T.slot a))
      (pow_nonneg (D.Qnn x) _) (mul_nonneg (T.hv a) (mul_nonneg (sq_nonneg _) T.hu))
  · rw [mul_zero]
    exact mul_nonneg (T.hv a) (mul_nonneg (mul_nonneg (sq_nonneg _) T.hu) (sq_nonneg _))

include T in
lemma one (a : α) (e : ι) (x : E) (w : Fin 1 → α) (eq : w 0 = a) :
    4^(D.S a).card * D.factor e a (D.Q x) ≤
      D.gain ⟨0,w⟩ * (T.v a * price T.u T.z (D.Q x) 0) := by
  refine (quadratic T a e x).trans ?_
  rw [price, Data.gain, if_neg (by simp [eq,T.tag])]
  have nn := T.hv a
  have hq := D.Qnn x
  have hu := T.hu
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (T.unit _ ⟨x,rfl⟩) (by decide : 2 ≤ 3)) (show 0 ≤ D.s^2*T.v a*T.u by positivity)
  linarith only [h, show 0 ≤ D.s^2*T.v a*T.u^2*D.Q x^4 by positivity]

include T in
lemma long (n : ℕ) (w : Fin (n+2) → α) (e : ι) (x : E) :
    ∏ i, (4^(D.S (w i)).card * D.factor e (w i) (D.Q x)) ≤
      D.s^2 * (∏ i, T.v (w i)) * (T.u^2 * D.Q x^6 * (T.z * D.Q x^2)^n) := by
  have q := D.Qnn x
  have hu := T.hu
  have hs := D.pos
  refine (prod_le_prod (fun _ _ => mul_nonneg (by positivity) (D.factor_nn _ _ q))
    (fun i _ => quadratic T _ e x)).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,pow_add]
  let y := D.s^2*T.u*D.Q x^2
  have vl : 0 ≤ ∏ i, T.v (w i) := prod_nonneg fun _ _ => T.hv _
  have yp : 0 ≤ y := by unfold y; positivity
  have ss : D.s^2 ≤ 1 := pow_le_one₀ hs.le D.small
  have yz : y ≤ T.z * D.Q x^2 := mul_le_mul_of_nonneg_right
    ((mul_le_of_le_one_left hu ss).trans T.rel) (sq_nonneg _)
  have ss' : (D.s^2)^2 ≤ D.s^2 := by nlinarith [sq_nonneg D.s]
  have yy : y^2 ≤ D.s^2 * (T.u^2 * D.Q x^6) := by
    unfold y
    rw [mul_pow,mul_pow,mul_assoc,← pow_mul (D.Q x)]
    exact mul_le_mul ss' (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (T.unit _ ⟨x,rfl⟩) (by decide : 2*2 ≤ 6)) (sq_nonneg _)) (by positivity) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ yp yz n) yy
    (sq_nonneg _) (pow_nonneg (yp.trans yz) _)) vl).trans_eq ?_
  ring

include T in
theorem envelope (e : ι) (w : Word α) (x : E) :
    D.envelope e w x * (∏ j, (4:ℝ)^(D.S (w.2 j)).card) ≤
      (∏ j, T.v (w.2 j))*price T.u T.z (D.Q x) w.1 := by
  rw [Data.envelope,Data.raw,div_mul_eq_mul_div,
    mul_assoc, mul_comm (∏ j, D.factor e (w.2 j) (D.Q x)), ← prod_mul_distrib,
    div_le_iff₀ (D.gain_pos w)]
  rcases w with ⟨(_|n),w⟩
  · simpa [mul_comm] using one T (w 0) e x w rfl
  · have g : D.gain ⟨n+1,w⟩ = D.s^2 := if_neg (by simp)
    rw [g]
    simp only [price]
    refine (mul_le_mul_of_nonneg_left (long T n w e x) (by positivity :
      (0:ℝ) ≤ (((n+2).factorial : ℝ)⁻¹))).trans_eq ?_
    ring

#print axioms quadratic
#print axioms envelope

end YMCS.Contour
