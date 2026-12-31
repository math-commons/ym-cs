import JetPairScales
import JetMeanLayer
/-!
# Inherited connected insertion through fusion

Before fusion an anchored mixed coefficient pays a diameter penalty.
Thereafter the cube of the scale ratio suffices. No fusion time or
lower bound on the lattice spacing enters the constant.
-/
set_option autoImplicit false
noncomputable section
open Finset Real
namespace YMCS.Marked.XJ.Match.Compatible.PairStep.Inherited
open YMCS.Curvature YMCS.Curvature.Scales

variable {k : ℤ} {J : ℕ} {x : ℕ → ℝ} {z c K B δ : ℝ}
  {T : Fin J → PairStep k} {A : ∀ i, Inherited (T i)}

/-- These are bounds on the full incoming marked field, modulo constants. -/
def Sizes (A : ∀ i, Inherited (T i)) (x : ℕ → ℝ) (c B : ℝ) :=
  ∀ i : Fin J, (x i ≤ 1 → (A i).w 0 ≤ B * (T i).output * x i ^ 3) ∧
    (1 < x i → (A i).w 0 ≤ B * (T i).output * x i ^ 6 * exp (-(2*c*x i)))

def majorant (c B : ℝ) := B * (exp c + Scales.price c 3)

lemma price_nn (hc : 0 < c) (hB : 0 ≤ B) : 0 ≤ majorant c B := by
  unfold majorant Scales.price
  positivity

lemma output_pos (s : PairStep k) : 0 < s.output := by
  have h := s.scale
  exact pos_of_mul_pos_left (h.symm ▸ zero_lt_one : 0 < s.output * s.ε^2) (sq_nonneg _)

lemma sizes_bound (h : Sizes A x c B) (hc : 0 < c) (hB : 0 ≤ B)
    (i : Fin J) (hi : 0 ≤ x i) :
    (A i).w 0 ≤ majorant c B * (T i).output ^ 1 * x i^3 * exp (-(c*x i)) := by
  have hf := output_pos (T i)
  have p : 0 ≤ Scales.price c 3 := by unfold Scales.price; positivity
  rw [majorant,pow_one, mul_add,add_mul,add_mul,add_mul]
  rcases le_or_gt (x i) 1 with t|t
  · refine ((h i).1 t).trans (le_add_of_le_of_nonneg ?_ (by positivity))
    have q := Real.one_le_exp_iff.mpr
      (sub_nonneg.mpr (mul_le_of_le_one_right hc.le t))
    rw [sub_eq_add_neg,Real.exp_add] at q
    exact (le_mul_of_one_le_right (by positivity) q).trans_eq (by ring)
  · refine ((h i).2 t).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    have q := mul_le_mul_of_nonneg_left (monomial hc hi 3)
      (show 0 ≤ B * (T i).output * x i ^ 3 * exp (-(c*x i)) by positivity)
    rw [show -(2*c*x i) = -(c*x i) + -(c*x i) by ring,Real.exp_add]
    refine le_trans (le_of_eq ?_) (q.trans_eq ?_) <;> ring

def budget (c B δ : ℝ) (R : ℕ) :=
  majorant c B * powerPrice δ (2*(1+R)) * Scales.reserve c (2-R)

lemma budget_nonneg (hc : 0 < c) (hd : 0 < δ) (hB : 0 ≤ B) (R : ℕ) :
    0 ≤ budget c B δ R :=
  mul_nonneg (mul_nonneg (price_nn hc hB) (powerPrice_pos hd _).le) (reserve_nonneg hc _)

theorem multiscale (h : Physical T x z c K δ) (d : Sizes A x c B)
    (hd : 0 < δ) (hc : 0 < c) (hz : 0 ≤ z) (hB : 0 ≤ B)
    {L : Fin J → ℕ → ℂ} (l : ∀ i, (T i).Below (L i)) :
    ∃ H : Fin J → ℕ → ℂ, (∀ i, (A i).Common (L i) (H i)) ∧
    ∀ R : ℕ, R ≤ 2 →
      (∑ i, ‖(A i).change - H i (2*(1+R))‖) ≤ budget c B δ R * z^R := by
  choose H a b using fun i => (A i).expansion (l i)
  refine ⟨H,a,fun R hR => ?_⟩
  let u := majorant c B * powerPrice δ (2*(1+R)) * z^R
  have nn : 0 ≤ u := mul_nonneg (mul_nonneg (price_nn hc hB) (powerPrice_pos hd _).le)
    (pow_nonneg hz _)
  have absum := mul_le_mul_of_nonneg_left (fin_scales h.steps hc (2-R)) nn
  rw [mul_sum] at absum
  refine le_trans (sum_le_sum fun i _ => (b i _).trans ?_) (absum.trans_eq ?_)
  · have hi := h.steps.nn i i.isLt.le
    have o := output_pos (T i)
    have p := price_nn hc hB
    let W := majorant c B * (T i).output ^ 1 * x i ^ 3
    have M : W ≤ majorant c B * (T i).output ^ 1 * x i ^ (2-R+1+R) := by
      rw [show 2-R+1+R = 3 by omega]
    refine le_trans ?_ (payment (T i).pos (T i).scale (h.spacing i) hd (h.width i)
      1 R (2-R+1) (by unfold W; positivity) M le_rfl)
    exact mul_le_mul_of_nonneg_right (sizes_bound d hc hB i hi)
      (pow_nonneg (mul_nonneg (div_nonneg (Jet.coefficient_pos _).le
        (T i).p.room.scale.le) (T i).pos.le) _)
  · unfold u budget
    ring

#print axioms multiscale
end YMCS.Marked.XJ.Match.Compatible.PairStep.Inherited
end
