import SignedFiveShrink
/-! A time length proportional to the period suffices, assembled from all gaps in the product. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

def slope (C : ℝ) := 2 * exp C + C

lemma slope_pos (h : 0 ≤ C) : 0 < slope C := by unfold slope; positivity

lemma gap_fraction (z : 0 ≤ β) (v : 0 < i) (h : s = g+u) (d₀ : 1+6*i ≤ g)
    (t : |penalty β k (2*i) s a b| ≤ C) :
    penalty β k s g a b ≤ slope C * ((u:ℝ)/((2*i:ℕ):ℝ)) := by
  have b₀ : 0 ≤ C := (abs_nonneg _).trans t
  have a₀ : 0 < s := by omega
  rw [split_price k a b (2*i) h a₀]
  have x := (price_estimates z v k a b u d₀).2.1
  rw [← h] at x
  have f := exp_log_gap ((le_abs_self _).trans x) t (by positivity)
  have d₁ : ((2*i:ℕ):ℝ) ≤ s := by exact_mod_cast (show 2*i ≤ s by omega)
  have e : (u:ℝ)/s * penalty β k (2*i) s a b ≤ (u:ℝ)/((2*i:ℕ):ℝ) * C := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans t) (by positivity : 0 ≤ (u:ℝ)/s)).trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
      (by positivity) d₁) b₀
  exact (add_le_add f e).trans_eq (by unfold slope; ring)

end YMCS.Marked.Shell.LocalPhase
end
