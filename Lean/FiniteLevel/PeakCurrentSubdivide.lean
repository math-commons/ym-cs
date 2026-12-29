import PeakCurrentPayment
/-!
# Exact telescoping of a uniform local estimate without differentiability
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}

theorem subdivide (f : ℝ → ℝ) (hp : 0 < a)
    (p : ∀ s t, Interval s t → t-s ≤ a → f t - f s ≤ b*(t-s)) :
    f 1 - f 0 ≤ b := by
  obtain ⟨n,z⟩ := exists_nat_gt (1/a)
  have pos : 0 < (n:ℝ) := lt_trans (by positivity) z
  have d : 1/(n:ℝ) ≤ a := by
    rw [div_le_iff₀ pos,mul_comm]
    exact (div_le_iff₀ hp).mp z.le
  let v := fun k : ℕ => (k:ℝ)/n
  have e (k : ℕ) (hk : k ∈ range n) :
      f (v (k+1)) - f (v k) ≤ b*(1/(n:ℝ)) := by
    have q₀ : v (k+1)-v k = 1/(n:ℝ) := by
      unfold v
      rw [← sub_div,Nat.cast_add,Nat.cast_one,add_sub_cancel_left]
    rw [← q₀]
    have t₀ : v (k+1) ≤ 1 :=
      (div_le_one pos).mpr (by exact_mod_cast (show k+1 ≤ n from mem_range.mp hk))
    have h₀ : 0 ≤ v k := by unfold v; positivity
    exact p _ _ ⟨h₀,sub_nonneg.mp (le_trans (by positivity : 0 ≤ 1/(n:ℝ)) q₀.ge),t₀⟩ (q₀.le.trans d)
  have sum₀ := sum_le_sum e
  rw [sum_range_sub (fun k => f (v k)),sum_const,card_range,nsmul_eq_mul,
    show v n = 1 from div_self pos.ne',show v 0 = 0 by simp [v]] at sum₀
  exact sum₀.trans_eq (by field_simp)

#print axioms subdivide

end YMCS.Peak.Lattice
