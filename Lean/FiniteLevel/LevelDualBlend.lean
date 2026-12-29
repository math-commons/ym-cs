import LevelSourceNonzero
/-!
# Combining the real and imaginary analytic entries with one scalar tilt
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Source
open YMCS.Torus YMCS.Torus.Vacuum
open Station Schwarz
variable {ι α : Type} [Fintype ι] {r C η : ℝ}
variable (T : Input ι α r) {q p : Vec ι}
variable [Fintype α] {ε : ℝ}
variable {γ : Type} [Fintype γ] (U : Input ι γ r) (z : ℂ)
def blend : Input ι (α ⊕ γ) r where
  S := Sum.elim T.S U.S
  some := by
    rintro (a|a)
    · exact T.some a
    · exact U.some a
  B := Sum.elim T.B (fun a => ‖z‖ * U.B a)
  f := Sum.elim T.f (fun a Y => z * U.f a Y)
  ctrl := by
    rintro (a|a)
    · exact T.ctrl _
    have h := U.ctrl a
    refine ⟨h.pos,mul_nonneg (norm_nonneg z) h.nn,
      fun x hx => analyticAt_const.mul (h.reg x hx),?_⟩
    intro y hy
    change ‖z * U.f a y‖ ≤ ‖z‖ * U.B a * r^2
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.bd y hy) (norm_nonneg z)
  dep := by
    rintro (a|a) X Y h
    · exact T.dep a _ _ h
    exact congrArg (z * ·) (U.dep a _ _ h)

lemma eval_blend (Y : Vec ι) : sumAt (blend T U z) Y = sumAt T Y + z * sumAt U Y := by
  rw [sumAt,Fintype.sum_sum_type,sumAt,sumAt,mul_sum]
  rfl

lemma blend_bill (i : ι) : bill (blend T U z) i = bill T i + ‖z‖ * bill U i := by
  rw [bill,Fintype.sum_sum_type,bill,bill,mul_sum]
  congr 1
  apply sum_congr rfl
  intro a _
  simp only [blend,Sum.elim_inr,Weak.bill]
  split <;> ring

#print axioms blend_bill
#print axioms eval_blend

end Source

end YMCS.Level.PureGuard
