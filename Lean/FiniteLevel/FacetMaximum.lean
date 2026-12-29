import FacetPhase
/-!
# The curvature at the origin of a bounded complex characteristic function
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Facet

open MarkedIntegral
variable {f g : ℝ → ℝ} {a : ℝ}

lemma maximum (p : ∀ t, f t ≤ f 0) (h : ∀ t, HasDerivAt f (g t) t)
    (k : HasDerivAt g a 0) : g 0 = 0 ∧ a ≤ 0 := by
  have m : IsLocalMax f 0 := Filter.Eventually.of_forall p
  have z := m.hasDerivAt_eq_zero (h 0)
  refine ⟨z,?_⟩
  by_contra! d
  obtain ⟨u,b,v⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (k.tendsto_slope_zero_right.eventually (lt_mem_nhds d))
  have i : 0 < u := b
  have c : Continuous f := continuous_iff_continuousAt.mpr fun t => (h t).continuousAt
  obtain ⟨s,e,t⟩ := exists_hasDerivAt_eq_slope f g i c.continuousOn (fun t _ => h t)
  have l : 0 < s⁻¹ • (g (0+s) - g 0) := v e
  rw [zero_add,z,sub_zero,smul_eq_mul,t] at l
  exact l.not_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr e.1.le)
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (p u)) (by linarith)))

lemma bounded {A : Field N → ℂ} (q : Continuous A) : MarkedIntegral.Bounded A := by
  obtain ⟨b,h⟩ := isCompact_univ.exists_bound_of_continuousOn q.continuousOn
  exact ⟨q.measurable,_,(norm_nonneg _).trans (h 1 (Set.mem_univ _)),
    fun U => h _ (Set.mem_univ _)⟩

theorem peak {A : Field N → ℂ} (β : ℝ) (k : ℤ) (q : Continuous A)
    (p : ∀ t : ℝ, ‖expectation β k (fun U => Complex.exp ((t:ℂ)*A U))‖ ≤ 1)
    (z : Z N β k ≠ 0) :
    (expectation β k A).re = 0 ∧ (expectation β k (fun U => A U ^ 2)).re ≤ 0 := by
  let H := density (N:=N) β k
  let R := fun (W : Field N → ℂ) (t : ℝ) => (MarkedIntegral.response (prior N) W A t / Z N β k).re
  have h (W : Field N → ℂ) (u : Integrable W (prior N)) (t : ℝ) :
      HasDerivAt (R W) (R (fun U => W U * A U) t) t :=
    ((MarkedIntegral.derivative u (bounded q) (t:ℂ)).div_const (Z N β k)).real_of_complex
  have e (W : Field N → ℂ) : R W 0 = ((∫ U, W U ∂prior N)/Z N β k).re := by
    simp [R,MarkedIntegral.response]
  have j : R H 0 = 1 := by rw [e]; change (Z N β k / Z N β k).re = 1; rw [div_self z]; rfl
  have i := density_integrable (N:=N) β k
  have v := maximum (f:=R H)
    (fun t => by rw [j];exact (Complex.re_le_norm _).trans (p t))
    (h H i) (h _ (times i (bounded q)) 0)
  rw [e,e] at v
  simpa only [expectation,H,sq,mul_assoc] using v

#print axioms maximum
#print axioms bounded
#print axioms peak
end Facet
end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
