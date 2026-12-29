import CloverShellSmoothQuotient
/-! Remove the bulk normalization from every order of a marked difference. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {w l h : ℕ} {ρ X Y : ℝ}
variable {U V : ℕ → ℂ} {α K : ℝ}

lemma quotient_positive (b : 0 < B) (c : 0 < D) (C : ℝ) (h : ℕ) :
    0 < quotientCost B C D h := by
  induction h with
  | zero => exact div_pos b c
  | succ h ih => exact lt_max_of_lt_left ih

theorem divide_window (p : 0 < D) (a : 0 ≤ α) (q : ∀ j ≤ h, D ≤ ‖V (s+j*d)‖)
    (u : Window d s h α B (U*V)) (v : Window d s h α C V) :
    Window d s h α (quotientCost B C D h) U := by
  induction h generalizing s with
  | zero =>
    intro j k e
    obtain rfl : j = 0 := by omega
    obtain rfl : k = 0 := by omega
    simp only [variation,zero_mul,add_zero,pow_zero,mul_one,quotientCost,le_div_iff₀ p]
    have y : D ≤ ‖V s‖ := by simpa using q 0 le_rfl
    exact (mul_le_mul_of_nonneg_left y (norm_nonneg _)).trans (by
      rw [← norm_mul]
      exact u.zero)
  | succ h ih =>
    have l := ih (s:=s) (fun j e => q j (by omega)) u.lower v.lower
    have r := ih (s:=s+d) (fun j e => by
      simpa only [Nat.add_mul,one_mul,Nat.add_assoc,Nat.add_comm d] using q (j+1) (by omega))
      u.next v.next
    rw [quotientCost]
    refine Window.extend (l.raise a (le_max_left _ _)) (r.raise a (le_max_left _ _)) ?_
    exact (high_quotient p (by simpa using q 0 (by omega)) u v r).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

lemma window_of_power {M : ℝ} (p : 0 < w)
    (u : ∀ j ≤ h, ∀ z ≥ s, (w:ℝ)^j * ‖variation d U j z‖ ≤ M*(d:ℝ)^j) :
    Window d s h (d/w:ℝ) M U := by
  intro j k a
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact u j (by omega) _ (by omega)

end Unpaired

end YMCS.Marked.Shell
end
