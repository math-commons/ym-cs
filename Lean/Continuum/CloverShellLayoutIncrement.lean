import CloverShellLayoutReflection
/-! With a fixed positive physical reflection margin, the signed unscaled two-link time increment is O(a). -/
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

open Half Reversal LinkRP

lemma length_step {a x : ℝ} (p : 0 < δ) (h : δ ≤ a*(2:ℝ)^j) (y : 0 ≤ x)
    (b : (4:ℝ)^j * x^2 ≤ C) : x ≤ Real.sqrt C / δ * a := by
  have g : 0 < (2:ℝ)^j := by positivity
  have v : (2:ℝ)^j*x ≤ Real.sqrt C := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul,show (2:ℝ)^2=4 by norm_num]
    exact b
  have a₀ : 0 ≤ a := nonneg_of_mul_nonneg_left (p.le.trans h) g
  rw [div_mul_eq_mul_div,le_div_iff₀ p,mul_comm x]
  exact (mul_le_mul_of_nonneg_right h y).trans (by
    rw [mul_assoc,mul_comm (Real.sqrt C)]
    exact mul_le_mul_of_nonneg_left v a₀)

theorem linear_step (k : ℤ) (l : L ∈ sizes) (i : 1 ≤ n) (b : 1 ≤ m) (t : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ o : Mesh 1 in approach thermalNode L,
      ∀ r : ℕ, (o.sides 2).val = r+1+r+1 →
      ∀ (p : Fin n → Label) (x : Fin n → Site o.sides)
        (q : Fin m → Label) (y : Fin m → Site o.sides) (u : ℤ) (j : ℕ),
        roomFor r x u (2^j) → insideCut r y → δ ≤ o.a*(2:ℝ)^j →
          scaledStep o.a (beta 1 o.a) k p x q y u ≤ C * o.a := by
  obtain ⟨C,c,v⟩ := uniform_step k l i b
  refine ⟨Real.sqrt C / δ,by positivity,?_⟩
  filter_upwards [v] with o a r e p x q y u j w g d
  have := o.pos
  exact length_step t d (by unfold scaledStep; positivity) (a r e p x q y u j w g)

end Unpaired

end YMCS.Marked.Shell
end
