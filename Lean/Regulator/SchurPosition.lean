import SchurMinimum

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}

/-! Physical normalization of the quadratic costs. Sum over ordered face
pairs and divide by two. These are Hessian values, twice the quadratic
terms of the action. -/

lemma parseval_sq {β : ℝ} (hb : 0 ≤ β) (u : Angle M) (i : Axis) :
    ∑ p, Complex.normSq (normalized β u p i) = β * ∑ x, Complex.normSq (u x i) := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self]
    using parseval hb u u i

def momentumSq (p : Mode M) := ∑ i, Complex.normSq (k p i)

lemma momentum_pos {p : Mode M} (hp : p ≠ 0) : 0 < momentumSq p := by
  simpa only [size,one_mul,momentumSq] using
    size_positive (h := fun _ => 1) (fun _ => zero_lt_one) (k_ne hp)

def wilson (M : Shape) : Cov M := fun p _ =>
  if p = 0 then 1 else (momentumSq p)⁻¹

lemma wilson_pos (M : Shape) : Positive (wilson M) := by
  intro p i
  by_cases hp : p = 0
  · simp [wilson,hp]
  · simpa only [wilson,if_neg hp,inv_pos] using momentum_pos hp

lemma wilson_face {p : Mode M} (hp : p ≠ 0) (i j : Axis) :
    FourierMinimum.face (h (wilson M) p) (k p) i j = 1 := by
  have pos := momentum_pos hp
  have e (i) : h (wilson M) p i = momentumSq p := by simp [h,wilson,hp]
  simp only [FourierMinimum.face,e,size,← mul_sum]
  change momentumSq p * momentumSq p / (momentumSq p * momentumSq p) = 1
  exact div_self (by positivity)

lemma force_pair {C : Cov M} (hc : Positive C) (a : Data M) {p : Mode M} (hp : p ≠ 0) :
    2 * (∑ i, (a p i * conj (current C a p i)).re) =
    ∑ i, ∑ j, FourierMinimum.face (h C p) (k p) i j *
      Complex.normSq (wedge (k p) (a p) i j) := by
  let F := pairing (h C p) (k p) (a p)
  have e (i) : a p i * conj (current C a p i) = ∑ j, F i j := by
    rw [current,if_neg hp,face_force (denom hc hp),map_sum,mul_sum]
    rfl
  simp_rw [e,Complex.re_sum]
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib,← Complex.add_re]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold F
  rw [pair_add,Complex.ofReal_re]

lemma wilson_force (a : Data M) (p : Mode M) :
    2 * (∑ i, (a p i * conj (current (wilson M) a p i)).re) =
    ∑ i, ∑ j, Complex.normSq (wedge (k p) (a p) i j) := by
  by_cases hp : p = 0
  · simp [current,hp,zero_k,wedge]
  · rw [force_pair (wilson_pos M) a hp]
    simp only [wilson_face hp,one_mul]

def faces (u : Angle M) :=
  (∑ i, ∑ j, ∑ x, Complex.normSq (curl (Prediction.d M) u x i j)) / 2

def links (u : Angle M) := ∑ i, ∑ x, Complex.normSq (u x i)

def value (β : ℝ) (C : Cov M) (u : Angle M) :=
  action C (normalized β u)

theorem wilson_value {β : ℝ} (hb : 0 ≤ β) (u : Angle M) :
    value β (wilson M) u = β * faces u := by
  rw [value,← self (wilson_pos M),pair,faces,← mul_div_assoc,
    eq_div_iff (by norm_num : (2:ℝ) ≠ 0),mul_comm, mul_sum]
  simp_rw [wilson_force]
  rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum,← parseval_sq hb (fun x _ => curl (Prediction.d M) u x i j) i]
  simp only [normalized_curl,wedge,k]

theorem noise_value {β τ : ℝ} (hb : 0 ≤ β) (ht : 0 < τ) (u v : Angle M) :
    cost (noiseCov M τ) (residual τ (normalized β u) (normalized β v)) =
      β / τ * links (u - v) := by
  have one (q i) : τ * Complex.normSq (residual τ (normalized β u) (normalized β v) q i) =
      Complex.normSq (normalized β (u - v) q i) / τ := by
    rw [residual,sub,Pi.sub_apply,Pi.sub_apply,map_div₀,Complex.normSq_ofReal]
    field_simp
  unfold cost noiseCov links
  simp_rw [one]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_div,parseval_sq hb]
  ring

def block (β τ : ℝ) (C : Cov (fine l M)) (v : Angle M) (u : Angle (fine l M)) :=
  value β C u + β/l.val/τ * links (v - (grid l M).full u)

theorem physical {β τ : ℝ} (hb : 0 < β) (ht : 0 < τ)
    (C : Cov (fine l M)) (v : Angle M) (u : Angle (fine l M)) :
    block β τ C v u = quadratic β τ C (normalized (β/l.val) v) u := by
  have low : 0 < β / l.val := div_pos hb (Nat.cast_pos.mpr l.property)
  rw [block,quadratic,noise_value low.le ht]
  rfl

theorem position_minimum {β τ : ℝ} (hb : 0 < β) (ht : 0 < τ) {C : Cov (fine l M)}
    (hc : Positive C) (v : Angle M) :
    IsLeast {r | ∃ u : Angle (fine l M), (grid l M).slice u ∧
      block β τ C v u = r} (value (β/l.val) (step l M τ C) v) := by
  simp_rw [physical hb ht C]
  exact minimum hb ht hc _

end
end YMCS.Torus.Schur
