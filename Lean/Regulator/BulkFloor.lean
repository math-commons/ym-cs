import BulkSample
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart Vacuum.Forest.Coupling
open Vacuum.Slice.Continuation.Combined.Axial (doubled halved input_ratio)
variable {a : ℝ} {m : ℕ+} {M : Shape}

def trim (R a : ℝ) (M : Shape) := ∀ j, R ≤ a*(M j).val

lemma tall_anchor (p : 0 < a) (v : a ≤ R) (e : |a*m.val-R| ≤ a/2)
    (g : trim (3*R) a M) : Vacuum.Forest.Tall (2*m.val) M := by
  intro j
  have y : ((2*m.val:ℕ):ℝ) ≤ (M j).val := by
    rw [← mul_le_mul_iff_right₀ p,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [v,(abs_le.mp e).2,g j]
  exact_mod_cast y

lemma double_full (m : ℕ+) : Full m.val (doubled m) := fun _ => rfl
lemma half_half (m : ℕ+) : Half m.val (halved m) := by
  intro i
  unfold halved
  split <;> rfl

lemma lower_scale (p : 0 < R) (v : a ≤ R) (e : |a*m.val-R| ≤ a/2) :
    (R/2)^2 ≤ a^2*(m.val:ℝ)^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (half_pos p).le (by linarith only [(abs_le.mp e).1,v]) _

end
end YMCS.Torus.ObservationGrid
