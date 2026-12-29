import ScreenVariation
import MeanLaw
/-!
# Keeping the whole equal-time test space through the thermal cutoff
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Layer
open Bridge Wall MomentCap WilsonLoop
variable {l : ℕ} {β : ℝ} {m n : ℕ}

lemma profile_estimate (h : Control N β l m n) (C : ℕ → Spatial N)
    {f : TraceBox → ℂ} (c : Continuous f) {M : ℝ} (p : 0 ≤ M) (b : ∀ v, ‖f v‖ ≤ M) :
    ‖regular β l (radiusAt m β) (fun U => f (profile C U)) -
      expectation β l (fun U => f (profile C U))‖ ≤ M * (24 / β^(4*n+2)) := by
  obtain ⟨d,e⟩ := even_time h.even
  have g : Continuous (fun X => f (WilsonLoop.layer C X)) := c.comp (layer_cont C)
  have z := against e h p (f:=fun X => f (WilsonLoop.layer C X)) (fun X => b _)
  rw [← difference_test e l β (radiusAt m β) g] at z
  simpa only [realization] using z

variable {W : ℕ → Shape} {b : ℕ → ℝ}

theorem profile_limit (t : Refinement W b) (l m : ℕ) (C : ∀ j, ℕ → Spatial (W j))
    {f : TraceBox → ℂ} (cf : Continuous f) :
    Tendsto (fun j => regular (b j) l (radiusAt m (b j)) (fun U => f (profile (C j) U)) -
      expectation (b j) l (fun U => f (profile (C j) U))) atTop (𝓝 0) := by
  obtain ⟨M,v⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have q : Tendsto (fun j => 24 / (b j)^(4*m+2)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : 4*m+2 ≠ 0)).comp t.grows)
  have z := q.const_mul |M|
  rw [mul_zero] at z
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ z
  filter_upwards [control t (l:ℤ) (le_refl m)] with j h
  exact profile_estimate h (C j) cf (abs_nonneg _) fun x => (v x (Set.mem_univ _)).trans (le_abs_self _)

def cappedLaw (b : ℕ → ℝ) (l m : ℕ) (C : ∀ j, ℕ → Spatial (W j)) (φ : ℕ → ℕ)
    (P : ProbabilityMeasure TraceBox) :=
  StrictMono φ ∧ ∀ f : TraceBox → ℂ, Continuous f →
    Tendsto (fun j => regular (b (φ j)) l (radiusAt m (b (φ j)))
      (fun U => f (profile (C (φ j)) U))) atTop (𝓝 (∫ v, f v ∂(P : Measure TraceBox)))

theorem same_limit (t : Refinement W b) (C : ∀ j, ℕ → Spatial (W j))
    (φ : ℕ → ℕ) (P : ProbabilityMeasure TraceBox) :
    cappedLaw b l m C φ P ↔ Converges b l C φ P := by
  constructor
  · rintro ⟨h,g⟩
    refine ⟨h,fun f cf => ?_⟩
    have q := (profile_limit t l m C cf).comp h.tendsto_atTop
    simpa only [Function.comp_def,sub_sub_cancel,sub_zero] using (g f cf).sub q
  · rintro ⟨h,g⟩
    refine ⟨h,fun f cf => ?_⟩
    have q := (profile_limit t l m C cf).comp h.tendsto_atTop
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using q.add (g f cf)

theorem all_orders (t : Refinement W b) (C : ∀ j, ℕ → Spatial (W j)) (l : ℕ) :
    ∃ (φ : ℕ → ℕ) (P : ProbabilityMeasure TraceBox), Converges b l C φ P ∧
      (∀ m, cappedLaw b l m C φ P) ∧
      ∀ D : ∀ j, ℕ → Spatial (W j), Average.negligible b C D → ∀ m, cappedLaw b l m D φ P := by
  obtain ⟨φ,P,h,g⟩ := Average.negligible.common t C l
  exact ⟨φ,P,h,fun _ => (same_limit t C φ P).mpr h,
    fun D q _ => (same_limit t D φ P).mpr (g D q)⟩

#print axioms profile_estimate
#print axioms profile_limit
#print axioms same_limit
#print axioms all_orders
end Layer

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
