import ScreenRate
import SourceMoments
/-!
# Complete mixed clover products and bounded layer insertions survive the same cutoff
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Layer
open MomentCap
variable {β a : ℝ} {k : ℤ} {h : ℕ+} {m n : ℕ}

theorem compare_clovers (d : Control N β k m n) (w : Ready (Torus.cube h) β k m n)
    (b : a*β = 4) (p : Fin n → Torus.Label) (v : Fin n → Site N) (L : List (Layer N i)) :
    ‖regular β k (radiusAt m β) (fun U => Layer.eval L U * raw a β k h m p v U) -
      expectation β k (fun U => Layer.eval L U * Cost.fieldProduct a β k h p v U)‖ ≤
        error n β := by
  obtain ⟨u,j⟩ := raw_cost w b p v
  have e := d.layers i L _ _ u
  have f := mixed_expectation d.even β k L j
  simp only [mul_sub] at f
  erw [← split_expectation β k ((continuous L).mul (raw_cont _ _ _ _ _ _ _))
    ((continuous L).mul (clean_cont _ _ _ _ _ _))] at f
  have r := residue_nn (request n β)
  have z := numeric n (zero_lt_one.trans d.beta) (by norm_num : (0:ℝ) ≤ 3072) d.small
  have y := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2048*β^4)
      (mul_le_mul_of_nonneg_right (by norm_num : (2048:ℝ) ≤ 3072) (by positivity : 0 ≤ β^4)) n) r
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (expectation β k (fun U => Layer.eval L U * raw a β k h m p v U)) _).trans
    ((add_le_add e f).trans ?_)
  rw [error]
  rw [div_eq_mul_inv] at z ⊢
  linarith only [y,z]

variable {W : ℕ → Shape} {b : ℕ → ℝ}

theorem uniform (t : Refinement W b) (l : ℤ) (m : ℕ) :
    ∀ᶠ j in atTop, ∀ (i : Axis) (L : List (Layer (W j) i)),
      ‖regular (b j) l (radiusAt m (b j)) (Layer.eval L) -
        expectation (b j) l (Layer.eval L)‖ ≤ 24 / (b j)^(4*m+2) := by
  filter_upwards [control t l (le_refl m)] with j u i L using u.estimate L

theorem limit (t : Refinement W b) (l : ℤ) (m : ℕ) (L : ∀ j, List (Layer (W j) i)) :
    Tendsto (fun j => regular (b j) l (radiusAt m (b j)) (Layer.eval (L j)) -
      expectation (b j) l (Layer.eval (L j))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((uniform t l m).mono fun j u => u i (L j)) ?_
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : 4*m+2 ≠ 0)).comp t.grows)

#print axioms compare_clovers
#print axioms uniform
#print axioms limit
end Layer

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
