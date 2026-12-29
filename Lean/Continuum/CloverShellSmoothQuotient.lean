import CloverShellSmoothRemainder
/-! Stable division on finite windows where the partition factor is bounded away from zero. -/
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

def quotientCost (B C D : ℝ) : ℕ → ℝ
  | 0 => B/D
  | h+1 => max (quotientCost B C D h)
      ((B+((2:ℝ)^(h+1)-1)*quotientCost B C D h*C)/D)

lemma Window.mono (v : Window d s h α C U) (l : j ≤ h) : Window d s j α C U :=
  fun _ _ u => v _ _ (u.trans l)

lemma Window.raise (v : Window d s h α C U) (a : 0 ≤ α) (l : C ≤ D) :
    Window d s h α D U :=
  fun _ _ u => (v _ _ u).trans (mul_le_mul_of_nonneg_right l (by positivity))

lemma Window.extend (u : Window d s h α C U) (v : Window d (s+d) h α C U)
    (w : ‖variation d U (h+1) s‖ ≤ C*α^(h+1)) : Window d s (h+1) α C U := by
  rintro j (_|k) a
  · rcases Nat.eq_or_lt_of_le (show j ≤ h+1 by omega) with rfl|t
    · simpa using w
    exact u j 0 (by omega)
  simpa only [Nat.add_mul,one_mul,Nat.add_assoc,Nat.add_comm d] using v j k (by omega)

lemma high_quotient (p : 0 < D) (a : D ≤ ‖V s‖)
    (u : Window d s (h+1) α B (U*V)) (v : Window d s (h+1) α C V)
    (y : Window d (s+d) h α K U) :
    ‖variation d U (h+1) s‖ ≤ ((B+((2:ℝ)^(h+1)-1)*K*C)/D)*α^(h+1) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  refine (mul_le_mul_of_nonneg_left a (norm_nonneg _)).trans ?_
  rw [← norm_mul]
  have z := norm_sub_le (variation d (U*V) (h+1) s)
    (variation d (U*V) (h+1) s - variation d U (h+1) s * V s)
  rw [sub_sub_cancel] at z
  rw [add_mul]
  exact z.trans (add_le_add u.high (product_remainder y v))

end Unpaired

end YMCS.Marked.Shell
end
