import ScalarDisk
import Thermal

/-!
Sum the terms of source order at least two by the absolute weighted
series. The scalar cancellation applies on the full real interval.
-/

namespace YMCS.AbsoluteScalar
open ScalarDisk
noncomputable section

variable {a B y : ℝ}

def Mass (a B : ℝ) (f : ℕ → ℝ) :=
  Summable (fun n => |f n| * a^n) ∧ (∑' n, |f n| * a^n) ≤ B

theorem remainder (ha : 0 < a) (_hb : 0 ≤ B) (hy : 0 ≤ y) (small : y ≤ a)
    {f : ℕ → ℝ} (bd : Mass a B f) :
    Summable (fun n => f n * y^n) ∧
    |eval f y - f 0 - f 1 * y| ≤ B*(y/a)^2 := by
  let v := fun n => f n * y^n
  have h1 : Summable v := bd.1.of_norm_bounded fun n => by
    simp only [v,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hy n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy small n) (abs_nonneg _)
  let g := fun n => |f (n+2)| * a^(n+2)
  have h2 : Summable (fun n => v (n+1)) := (summable_nat_add_iff 1).mpr h1
  have hs : Summable g := (summable_nat_add_iff 2).mpr bd.1
  have sum : ∑' n, g n ≤ B := by
    have ht := bd.2
    have h' := (summable_nat_add_iff 1).mpr bd.1
    rw [bd.1.tsum_eq_zero_add,h'.tsum_eq_zero_add] at ht
    exact (le_add_of_nonneg_left (by positivity)).trans
      ((le_add_of_nonneg_left (by positivity)).trans ht)
  have h0 := div_nonneg hy ha.le
  have hl := (div_le_one ha).mpr small
  have dom (n : ℕ) : ‖v (n+2)‖ ≤ g n * (y/a)^2 := by
    simp only [v,g,Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hy _)]
    calc
      _ = |f (n+2)| * a^(n+2)*(y/a)^(n+2) := by
        rw [div_pow]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one h0 hl (by omega)) (by positivity)
  have ht := tsum_of_norm_bounded (hs.mul_right ((y/a)^2)).hasSum dom
  rw [tsum_mul_right,Real.norm_eq_abs] at ht
  have eq : eval f y - f 0 - f 1 * y = ∑' n, v (n+2) := by
    change (∑' n, v n) - _ - _ = _
    rw [h1.tsum_eq_zero_add,h2.tsum_eq_zero_add]
    simp only [show v 0 = f 0 by simp [v], show v 1 = f 1 * y by simp [v], Nat.add_assoc]
    ring
  rw [eq]
  exact ⟨h1,ht.trans (mul_le_mul_of_nonneg_right sum (sq_nonneg _))⟩

variable {V : Type*} [AddCommGroup V] [Module ℝ V]


/-- Here y is the inverse output coupling and b the input coupling.
The three series need the full disk estimate. The fourth input, b
times the inherited difference, only needs its first coefficient. -/
theorem cancellation (ha : 0 < a) (hb : 0 ≤ B) (hy : 0 ≤ y) (small : y ≤ a)
    (f : V → ℕ → ℝ) (A E P : V) (b : ℝ) (pos : 0 < b) (step : 1 ≤ b*y)
    (common : ∀ X, f X 0 = f 0 0)
    (L : V →ₗ[ℝ] ℝ) (linear : ∀ X, f X 1 = L X)
    (dA : Mass a B (f A)) (dE : Mass a B (f E)) (dP : Mass a B (f P))
    (fourth : |f (b • difference A E P) 1| * a ≤ B) :
    |eval (f A) y - (eval (f E) y + eval (f P) y)/2| ≤
      B * (1/a + 2/a^2) * y^2 := by
  let q := L A - (L E + L P) / 2
  have h4 : b * |q| * a ≤ B := by
    rw [linear,map_smul,difference,map_sub,map_smul,map_add,smul_eq_mul,smul_eq_mul,
      abs_mul,abs_of_pos pos] at fourth
    unfold q
    rw [show (L E + L P)/2 = 1/2*(L E + L P) by ring]
    exact fourth
  have bound : |q| ≤ B*y/a := by
    apply (le_div_iff₀ ha).mpr
    calc
      _ ≤ b*y * (|q| * a) := le_mul_of_one_le_left (by positivity) step
      _ = b*|q| * a*y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 hy
  have first : |q*y| ≤ (B*y/a)*y := by
    rw [abs_mul,abs_of_nonneg hy]
    exact mul_le_mul_of_nonneg_right bound hy
  have r (X : V) (hd : Mass a B (f X)) :
      |eval (f X) y - f 0 0 - L X * y| ≤ B*(y/a)^2 := by
    rw [← common X, ← linear X]
    exact (remainder ha hb hy small hd).2
  rw [show B*(1/a + 2/a^2)*y^2 = (B*y/a)*y + 2*B*(y/a)^2 by ring]
  dsimp [q] at first
  rw [abs_le] at first ⊢
  constructor <;> linarith [abs_le.mp (r A dA), abs_le.mp (r E dE), abs_le.mp (r P dP)]

end
end YMCS.AbsoluteScalar
