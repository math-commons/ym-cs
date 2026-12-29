import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
/-!
# Scalar cancellation from the disk of sources

The coefficients are real parts of the allocated log at identity. They
can also be real parts of its difference between two periods. In either
case the disk bound B is paid only once. The bound on the derivative
for the fourth input is enough, with no general operator norm required.
-/

noncomputable section
namespace YMCS.ScalarDisk

def eval (f : ℕ → ℝ) (y : ℝ) := ∑' n, f n * y^n

variable {a B y : ℝ}

def Disk (a B : ℝ) (f : ℕ → ℝ) := ∀ n, |f n| * a^n ≤ B

theorem remainder (ha : 0 < a) (hb : 0 ≤ B) (hy : 0 ≤ y) (small : y ≤ a/2)
    {f : ℕ → ℝ} (bd : Disk a B f) :
    Summable (fun n => f n * y^n) ∧
    |eval f y - f 0 - f 1 * y| ≤ 2*B*(y/a)^2 := by
  let v := fun n : ℕ => f n * y^n
  let g := fun n : ℕ => (B*(y/a)^2)*(1/2:ℝ)^n
  have hr : y/a ≤ 1/2 := (div_le_iff₀ ha).mpr (by linarith)
  have hs : HasSum g (2*B*(y/a)^2) := by
    have h := (hasSum_geometric_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
      (by norm_num)).mul_left (B*(y/a)^2)
    rw [show 2*B*(y/a)^2 = (B*(y/a)^2)*(1-1/2:ℝ)⁻¹ by ring]
    exact h
  have dom (n : ℕ) : ‖v (n+2)‖ ≤ g n := by
    dsimp [v,g]
    rw [abs_mul,abs_of_nonneg (pow_nonneg hy _)]
    calc
      _ = (|f (n+2)| * a^(n+2)) * (y/a)^(n+2) := by
        rw [div_pow]
        field_simp
      _ ≤ B * (y/a)^(n+2) := mul_le_mul_of_nonneg_right (bd _) (by positivity)
      _ = B*(y/a)^2*(y/a)^n := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr n)
        (by positivity)
  have hv : Summable (fun n => ‖v (n+2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) dom hs.summable
  have h1 : Summable v := (summable_nat_add_iff 2).mp hv.of_norm
  have h2 : Summable (fun n => v (n+1)) := (summable_nat_add_iff 1).mpr h1
  refine ⟨h1,?_⟩
  have ht := (norm_tsum_le_tsum_norm hv).trans (hv.tsum_le_tsum dom hs.summable)
  rw [hs.tsum_eq, Real.norm_eq_abs] at ht
  have eq : eval f y - f 0 - f 1 * y = ∑' n, v (n+2) := by
    change (∑' n, v n) - _ - _ = _
    rw [h1.tsum_eq_zero_add,h2.tsum_eq_zero_add]
    simp only [show v 0 = f 0 by simp [v], show v 1 = f 1 * y by simp [v], Nat.add_assoc]
    ring
  rwa [eq]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def difference (A E P : V) : V := A - (1/2:ℝ) • (E + P)

/-- Here y is the inverse output coupling and b the input coupling.
The three series need the full disk estimate. The fourth input, b
times the inherited difference, only needs its first coefficient. -/
theorem cancellation (ha : 0 < a) (hb : 0 ≤ B) (hy : 0 ≤ y) (small : y ≤ a/2)
    (f : V → ℕ → ℝ) (A E P : V) (b : ℝ) (pos : 0 < b) (step : 1 ≤ b*y)
    (common : ∀ X, f X 0 = f 0 0)
    (L : V →ₗ[ℝ] ℝ) (linear : ∀ X, f X 1 = L X)
    (dA : Disk a B (f A)) (dE : Disk a B (f E)) (dP : Disk a B (f P))
    (fourth : |f (b • difference A E P) 1| * a ≤ B) :
    |eval (f A) y - (eval (f E) y + eval (f P) y)/2| ≤
      B * (1/a + 4/a^2) * y^2 := by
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
  have r (X : V) (hd : Disk a B (f X)) :
      |eval (f X) y - f 0 0 - L X * y| ≤ 2*B*(y/a)^2 := by
    rw [← common X, ← linear X]
    exact (remainder ha hb hy small hd).2
  rw [show B*(1/a + 4/a^2)*y^2 = (B*y/a)*y + 4*B*(y/a)^2 by ring]
  dsimp [q] at first
  rw [abs_le] at first ⊢
  constructor <;> linarith [abs_le.mp (r A dA), abs_le.mp (r E dE), abs_le.mp (r P dP)]

end YMCS.ScalarDisk
