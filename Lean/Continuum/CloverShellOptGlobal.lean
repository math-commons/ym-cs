import CloverShellOptWindow
/-! The full translation group always gives an explicit baseline for the minimizing local price. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}
variable {A D₀ : Finset (Site N)}
variable {P Q W J : Finset (Site N)} {z : Site N} {m d : ℕ}

lemma best_observed (w : A.Nonempty) (W P : Finset (Site N)) (β : ℝ) (k : ℤ) :
    best W P β k ≤ localFee A W (P ∪ wings W) β k *
      (collisions W (P ∪ wings W)).card / A.card :=
  best_le w W P β k

lemma best_global (g : 0 ≤ β) (k : ℤ) (W P : Finset (Site N)) :
    best W P β k ≤ (ratio N β k^2 - 1) *
      (collisions W (P ∪ wings W)).card / Fintype.card (Site N) := by
  refine (best_observed univ_nonempty W P β k).trans ?_
  rw [card_univ]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (fee_global _ _ _ g k) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem best_zero (g : 0 ≤ β) (W P : Finset (Site N)) : best W P β 0 = 0 := by
  have t := best_global g 0 W P
  rw [ratio_zero _ g,one_pow,sub_self,zero_mul,zero_div] at t
  exact t.antisymm (best_nn _ _ _ _)

theorem exact_pure (β : ℝ) (b : Continuous f) (W : Finset (Site N)) :
    expectation β 0 f = expectation β 0 (relax (W : Set (Site N)) β f) :=
  by
    have t := test_against (W : Set (Site N)) β b
      (h:=fun _ => (1:ℂ)) continuous_const (fun _ _ => rfl)
    simpa only [mul_one] using t

end YMCS.Marked.Shell
end
