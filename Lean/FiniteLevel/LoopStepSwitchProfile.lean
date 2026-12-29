import LoopStepSwitchRatio
/-!
# Relative shape control via convergent auxiliary profiles
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Switch
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison

variable {M : Shape}

theorem profile {X : ℕ → Laws M} {v : ℕ → ℂ} {m B : ℝ}
    (t : 0 < B) (y : 0 < m) (a : ∀ i, v i ≠ 0)
    (l : ∀ i U, (X i).a U ≠ 0 → m ≤ ‖(X i).a U / v i‖)
    (r : ∀ i j U, (X i).a U = 0 → (X j).a U = 0)
    (upper : ∀ i U, ‖(X i).a U / v i‖ ≤ B)
    (h : ∀ b : ℝ, 0 < b → ∃ Y : ℕ → Field M → ℂ, ∃ s : ℕ → ℂ,
      Uniform (fun i U => Y i U / (v i * s i)) ∧
      ∀ᶠ i in atTop, ‖s i - 1‖ ≤ b ∧
        ∀ U, ∃ r : ℂ, ‖r - 1‖ ≤ b ∧ Y i U = (X i).a U * r) :
    Thermal.Coherent X := by
  refine Thermal.coherent y a l r ?_
  apply transfer
  intro ε e
  let b := min (1/2) (ε/(4*B))
  have p : 0 < b := by unfold b; positivity
  have q : 4*b*B ≤ ε := by
    have d := (le_div_iff₀ (by positivity : 0 < 4*B)).mp
      (show b ≤ ε/(4*B) by exact min_le_right ..)
    linarith only [d]
  obtain ⟨Y,s,c,g⟩ := h b p
  refine ⟨_,c,?_⟩
  filter_upwards [g] with i u U
  obtain ⟨r,w,d⟩ := u.2 U
  exact (renormalize (min_le_left _ _) w u.1 d (a i)).trans
    ((mul_le_mul_of_nonneg_left (upper i U) (by positivity : 0 ≤ 4*b)).trans q)

theorem geometric {b : ℕ → ℝ} {h : ℕ} :
    Tendsto (fun j : ℕ => 2*b h*(1/2:ℝ)^(j-h)) atTop (𝓝 0) := by
  have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).comp (tendsto_sub_atTop_nat h)).const_mul (2*b h)
  simpa using t

end Switch

end Step

#print axioms Step.Switch.profile
#print axioms Step.Switch.geometric

end YMCS.Torus.WilsonLoop.Time
