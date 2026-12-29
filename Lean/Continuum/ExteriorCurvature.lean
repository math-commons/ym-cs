import ExteriorThermal
/-! Propagating a three-moment fit via its nonnegative discrete second
differences. Intended for extending the spatial square before the rank test. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {w : ℕ → ℝ} {s : Finset ℕ} {i m : ℕ}

variable {B d : ℝ} {P : ℕ → ℝ}

def curvature (P : ℕ → ℝ) (n : ℕ) := P (n+3)-2*P (n+2)+P (n+1)

lemma curvature_sum (a : ∀ m : ℕ, 0 < m → HasSum (fun i => w i ^ m) (P m)) (n : ℕ) :
    HasSum (fun i => w i^n * (w i*(w i-1)^2)) (curvature P n) := by
  have u := ((a (n+3) (by omega)).sub ((a (n+2) (by omega)).mul_left 2)).add
    (a (n+1) (by omega))
  have e (i : ℕ) : w i^n * (w i*(w i-1)^2) =
      w i^(n+3)-2*w i^(n+2)+w i^(n+1) := by
    simp only [pow_add]
    ring
  simp_rw [e]
  exact u

theorem curvature_bound (a : ∀ m : ℕ, 0 < m → HasSum (fun i => w i ^ m) (P m))
    (hw : ∀ i, 0 ≤ w i) (b : P 1 ≤ B) (n : ℕ) :
    0 ≤ curvature P n ∧ curvature P n ≤ B^n * curvature P 0 := by
  have z : HasSum (fun i => w i * (w i-1)^2) (curvature P 0) := by
    simpa only [pow_zero,one_mul] using curvature_sum a 0
  have t : HasSum w (P 1) := by simpa using a 1 one_pos
  have h : ∀ i, w i ≤ B := fun i => (le_hasSum t i (fun j _ => hw j)).trans b
  refine ⟨hasSum_le (fun i => mul_nonneg (pow_nonneg (hw i) n)
    (mul_nonneg (hw i) (sq_nonneg _))) hasSum_zero (curvature_sum a n),?_⟩
  exact hasSum_le (fun i => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (hw i) (h i) n) (mul_nonneg (hw i) (sq_nonneg _)))
    (curvature_sum a n) (z.mul_left _)

theorem moment_spread (a : ∀ m : ℕ, 0 < m → HasSum (fun i => w i ^ m) (P m))
    (hw : ∀ i, 0 ≤ w i) (b : P 1 ≤ B) (hb : 0 ≤ B) (he : 0 ≤ ε)
    (e : ∀ m : ℕ, 1 ≤ m → m ≤ 3 → |P m - d| ≤ ε) (n : ℕ) :
    |P (n+1) - d| ≤ (B+7)^n * ε ∧ |P (n+2) - d| ≤ (B+7)^n * ε := by
  have w₀ : curvature P 0 ≤ 4*ε := by
    change P 3 - 2*P 2 + P 1 ≤ 4*ε
    linarith [(abs_le.mp (e 1 (by decide) (by decide))).2,
      (abs_le.mp (e 2 (by decide) (by decide))).1,
      (abs_le.mp (e 3 (by decide) (by decide))).2]
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    exact ⟨e _ (by decide) (by decide),e _ (by decide) (by decide)⟩
  | succ n ih =>
    have u := curvature_bound a hw b n
    have v : curvature P n ≤ (B+7)^n * (4*ε) :=
      u.2.trans (mul_le_mul (pow_le_pow_left₀ hb (by linarith) n)
        w₀ (curvature_bound a hw b 0).1 (by positivity))
    have p : 7*((B+7)^n*ε) ≤ (B+7)^(n+1)*ε := by
      rw [pow_succ]
      linarith only [show 0 ≤ B*(B+7)^n*ε by positivity]
    obtain ⟨q,t⟩ := abs_le.mp ih.1
    obtain ⟨l,k⟩ := abs_le.mp ih.2
    unfold curvature at u v
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith

end Exterior
end YMCS.Five
end
