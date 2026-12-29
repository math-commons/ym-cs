import CellScaleTest
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

variable {m : ℕ}

variable {α δ : ℝ}

theorem joined (f : Test M) (h : ∀ U, 0 ≤ F U) (a : Integrable F (prior M))
    (v : 0 < z) (b : 1 ≤ B) (p : 0 < α) (d : 0 ≤ δ) (w : 0 ≤ A)
    (t : ∀ e s, 0 ≤ s → probability F e s ≤ exp A * B^11 * exp (-(α*s*B)))
    (u : z = ∫ U, F U ∂prior M) :
    (∫ U, F U * (alert (allowance A α δ B) f).w U ∂prior M) / z ≤
    risk M δ B + (∫ U, F U * f.w U ∂prior M) / z := by
  let s := allowance A α δ B
  obtain ⟨m,n⟩ := allowable w p d b
  have g : ∀ e : Site M × Axis, (∫ U, F U * (badFace s e).w U ∂prior M) / z ≤
      exp (-(α*s*B-A-11*log B)) := by
    intro e
    rw [factor_price (zero_lt_one.trans_le b),at_face,u]
    exact t _ _ m
  have y := face_union m h a v g
  rw [factor_price (zero_lt_one.trans_le b),n] at y
  refine le_trans ?_ (add_le_add y le_rfl)
  rw [← add_div,← integral_add ((exterior M s).weight a) (f.weight a)]
  refine div_le_div_of_nonneg_right (integral_mono ((alert s f).weight a)
    (((exterior M s).weight a).add (f.weight a)) ?_) v.le
  intro U
  simp only [alert,← mul_add]
  exact mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (f.lo _))
    (le_add_of_nonneg_left (Test.lo _ _))) (h _)
end
end YMCS.Torus.Vacuum.Forest
