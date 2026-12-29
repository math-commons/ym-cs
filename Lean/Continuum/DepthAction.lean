import DepthFreeLimit

/-! Stability of the projected action in the covariance. A direct
dual estimate avoids dividing by the longitudinal momentum. -/
set_option autoImplicit false
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Schur.Depth
open YMCS.TreeQuotient YMCS.Torus.Cells
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {p : Mode (fine l M)}

variable {τ E : ℝ} {C D : Cov M}

def sizeSq (a : Data M) := ∑ p, ∑ i, Complex.normSq (a p i)

lemma young (a z : ℂ) (τ : ℝ) :
    2*τ*(a * conj z).re ≤ Complex.normSq a + τ^2*Complex.normSq z := by
  have w := Complex.normSq_nonneg (a - τ*z)
  rw [Complex.normSq_sub,map_mul,Complex.normSq_ofReal,map_mul,Complex.conj_ofReal,
    mul_left_comm a,Complex.re_ofReal_mul] at w
  linarith only [w]

lemma size_bound (t : 0 < τ) (b : ∀ p i, τ ≤ C p i) (a : Data M) :
    τ^2 * sizeSq (current C a) ≤ sizeSq a := by
  have pc : Positive C := fun p i => t.trans_le (b p i)
  let j := current C a
  have h : τ*(τ * sizeSq j) ≤ τ * action C a := by
    refine mul_le_mul_of_nonneg_left ?_ t.le
    unfold action cost
    simp only [sizeSq,mul_sum]
    exact sum_le_sum fun p _ => sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (b p i) (Complex.normSq_nonneg _)
  have x : 2*τ*action C a ≤ sizeSq a + τ^2*sizeSq j := by
    rw [← Schur.self pc a]
    simp only [pair,sizeSq,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun p _ => sum_le_sum fun i _ => young _ _ _
  change τ^2 * sizeSq j ≤ _
  linarith only [h,x]

lemma cost_delta (z : Data M) (b : ∀ p i, D p i - C p i ≤ E) :
    cost D z - cost C z ≤ E*sizeSq z := by
  simp only [cost,sizeSq,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun p _ => sum_le_sum fun i _ => ?_
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (b p i) (Complex.normSq_nonneg _)

lemma action_rise (t : 0 < τ) (c : ∀ p i, τ ≤ C p i) (d : Positive D)
    (b : ∀ p i, D p i - C p i ≤ E) (e : 0 ≤ E) (a : Data M) :
    action C a - action D a ≤ (E/τ^2)*sizeSq a := by
  have pc : Positive C := fun p i => t.trans_le (c p i)
  have z := cost_nonneg d (current D a - current C a)
  rw [square d a (horizontal pc a),Schur.self pc a] at z
  have s := cost_delta (current C a) b
  have v : action C a - action D a ≤ E*sizeSq (current C a) := by
    change cost D _ - action C a ≤ _ at s
    linarith only [s,z]
  apply v.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc,mul_comm _ (τ^2)]
  exact mul_le_mul_of_nonneg_left (size_bound t c a) e

theorem action_bound (t : 0 < τ) (c : ∀ p i, τ ≤ C p i) (d : ∀ p i, τ ≤ D p i)
    (b : ∀ p i, |C p i - D p i| ≤ E) (e : 0 ≤ E) (a : Data M) :
    |action C a - action D a| ≤ (E/τ^2)*sizeSq a :=
  abs_sub_le_iff.mpr
    ⟨action_rise t c (fun p i => t.trans_le (d p i)) (fun p i => (abs_sub_le_iff.mp (b p i)).2) e a,
     action_rise t d (fun p i => t.trans_le (c p i)) (fun p i => (abs_sub_le_iff.mp (b p i)).1) e a⟩

theorem value_bound (t : 0 < τ) (c : ∀ p i, τ ≤ C p i) (d : ∀ p i, τ ≤ D p i)
    (b : ∀ p i, |C p i - D p i| ≤ E) (e : 0 ≤ E) {β : ℝ} (hb : 0 ≤ β) (u : Angle M) :
    |value β C u - value β D u| ≤ (E/τ^2)*(β*links u) := by
  have g : sizeSq (normalized β u) = β*links u := by
    rw [sizeSq,sum_comm,links,mul_sum]
    exact sum_congr rfl fun i _ => parseval_sq hb u i
  rw [← g]
  exact action_bound t c d b e _

end
end YMCS.Torus.Schur.Depth
