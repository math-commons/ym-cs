import SchurModes

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}

/-! The output potential modulo gradients is encoded by its transverse
force. At zero momentum all constant potentials are free. The arbitrary
positive diagonal at that point will never be inverted in a cost. -/

def h (C : Cov M) (q : Mode M) (i : Axis) : ℝ := (C q i)⁻¹
def current (C : Cov M) (a : Data M) : Data M := fun q =>
  if q = 0 then 0 else force (h C q) (k q) (a q)
def shift (C : Cov M) (a : Data M) (q : Mode M) :=
  if q = 0 then 0 else adjust (h C q) (k q) (a q)

lemma hpos {C : Cov M} (hc : Positive C) (q : Mode M) (i : Axis) : 0 < h C q i :=
  inv_pos.mpr (hc q i)

lemma normalized_diag {C : Cov M} (hc : Positive C) (q : Mode M) (i : Axis) :
    C q i * h C q i = 1 := mul_inv_cancel₀ (hc q i).ne'

lemma denom {C : Cov M} (hc : Positive C) {p : Mode M} (hp : p ≠ 0) :
    0 < size (h C p) (k p) :=
  size_positive (hpos hc p) (k_ne hp)

lemma horizontal {C : Cov M} (hc : Positive C) (a : Data M) :
    Horizontal (current C a) := by
  refine ⟨by simp [current],fun p => ?_⟩
  by_cases hp : p = 0
  · simp [current,hp,orthogonal]
  rw [current,if_neg hp]
  exact force_orthogonal (denom hc hp) _

lemma current_eq {C : Cov M} (hc : Positive C) (a : Data M) {p : Mode M} (hp : p ≠ 0)
    (i : Axis) :
    (C p i:ℂ) * current C a p i = a p i - shift C a p * k p i := by
  rw [current,shift,if_neg hp,if_neg hp,force,← mul_assoc,← Complex.ofReal_mul,
    normalized_diag hc,Complex.ofReal_one,one_mul]

theorem current_fit {C : Cov M} (hc : Positive C) (a : Data M) {z : Data M}
    (hz : Horizontal z)
    (fit : ∀ p, p ≠ 0 → ∃ t : ℂ, ∀ i, a p i = (C p i:ℂ) * z p i + t * k p i) :
    current C a = z := by
  funext p
  by_cases hp : p = 0
  · rw [hp,(horizontal hc a).1,hz.1]
  rw [current,if_neg hp]
  obtain ⟨_,ht⟩ := fit p hp
  exact recover (denom hc hp) (normalized_diag hc p) (hz.2 p) ht

lemma same_faces {C : Cov M} (hc : Positive C) {u v : Angle M} (β : ℝ)
    (eq : curl (Prediction.d M) u = curl (Prediction.d M) v) :
    current C (normalized β u) = current C (normalized β v) := by
  funext q i
  by_cases hq : q = 0
  · simp [current,hq]
  rw [current,current,if_neg hq,if_neg hq,face_force (denom hc hq),
    face_force (denom hc hq)]
  refine sum_congr rfl (fun j _ => ?_)
  have e : wedge (k q) (normalized β u q) j i =
      wedge (k q) (normalized β v q) j i := by
    unfold wedge k
    rw [← normalized_curl,← normalized_curl,eq]
  rw [e]

def cost (C : Cov M) (z : Data M) : ℝ :=
  ∑ p, ∑ i, C p i * Complex.normSq (z p i)

def pair (v z : Data M) : ℝ :=
  ∑ p, ∑ i, (v p i * conj (z p i)).re

def action (C : Cov M) (a : Data M) : ℝ := cost C (current C a)

lemma cost_nonneg {C : Cov M} (hc : Positive C) (z : Data M) :
    0 ≤ cost C z :=
  sum_nonneg fun p _ => sum_nonneg fun i _ =>
    mul_nonneg (hc p i).le (Complex.normSq_nonneg _)

lemma cost_zero {C : Cov M} (hc : Positive C) (z : Data M) :
    cost C z = 0 ↔ z = 0 := by
  unfold cost
  rw [sum_eq_zero_iff_of_nonneg (fun q _ => sum_nonneg fun i _ =>
    mul_nonneg (hc q i).le (Complex.normSq_nonneg _))]
  simp only [sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (hc _ i).le (Complex.normSq_nonneg _)),mem_univ,forall_true_left,
    mul_eq_zero,Complex.normSq_eq_zero,funext_iff,Pi.zero_apply]
  exact forall_congr' fun p => forall_congr' fun i =>
    or_iff_right (hc p i).ne'

lemma erase {z : Vec} {p : Mode M} (hz : orthogonal (k p) z) (t : ℂ) :
    ∑ i, ((t * k p i) * conj (z i)).re = 0 := by
  have e := congrArg (conj : ℂ → ℂ) hz
  simp only [map_sum,map_mul,starRingEnd_self_apply,map_zero] at e
  simp only [← Complex.re_sum,mul_assoc,← mul_sum,e,mul_zero,Complex.zero_re]

lemma dual {C : Cov M} (hc : Positive C) (a : Data M) {z : Data M}
    (hz : Horizontal z) :
    pair a z = ∑ p, ∑ i, C p i * (current C a p i * conj (z p i)).re := by
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p = 0
  · simp [hp,hz.1]
  have aux (i : Axis) : C p i * (current C a p i * conj (z p i)).re =
      (a p i * conj (z p i)).re - (shift C a p * k p i * conj (z p i)).re := by
    rw [← Complex.re_ofReal_mul,← mul_assoc,current_eq hc a hp,sub_mul,Complex.sub_re]
  simp_rw [aux]
  rw [sum_sub_distrib,erase (hz.2 p),sub_zero]

lemma self {C : Cov M} (hc : Positive C) (a : Data M) :
    pair a (current C a) = action C a := by
  rw [dual hc a (horizontal hc a)]
  simp only [action,cost,Complex.mul_conj,Complex.ofReal_re]

theorem square {C : Cov M} (hc : Positive C) (a : Data M) {z : Data M}
    (hz : Horizontal z) :
    cost C (current C a - z) = action C a + cost C z - 2 * pair a z := by
  rw [dual hc a hz]
  simp only [cost,action,Pi.sub_apply,Complex.normSq_sub,mul_sub,mul_add,
    sum_add_distrib,sum_sub_distrib,mul_sum]
  simp only [mul_left_comm (2:ℝ)]

end
end YMCS.Torus.Schur
