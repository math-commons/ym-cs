import ResolvedDetection
/-!
# Uniform convergence of bounded observations across the admissible coupling band
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Resolved

open YMCS.Torus YMCS.Torus.Vacuum MeasureTheory Filter Real
open scoped Topology
variable {N : Shape}

open Polynomial
variable {f : Field N → ℝ} {d : Field N → ℂ} {P Q : ℂ[X]} {C₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step
variable {l : ℕ+} {k : ℤ} {τ F V L B : ℝ}


def band (N : Shape) (V L B : ℝ) := {x | x ∈ Set.Icc L B ∧ Canonical.Inside V N x}

theorem compact (N : Shape) (V B : ℝ) (u : 0 < L) : IsCompact (band N V L B) := by
  have e : band N V L B = Set.Icc L B ∩ {x : ℝ | Forest.count N ≤ V*x^3} := by
    ext x
    exact ⟨fun p => ⟨p.1,p.2.2⟩,fun p => ⟨p.1,u.trans_le p.1.1,p.2⟩⟩
  rw [e]
  exact isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))

theorem uniform (g : Canonical.Family l τ k V) (u : 0 < L) (w : 0 < B) {T : Field N → ℂ}
    (r : Measurable T) {C₀ : ℝ} (y : ∀ U, ‖T U‖ ≤ C₀) :
    TendstoUniformlyOn (fun n x => (observed l τ k n x N).normalizedProbe T)
      (fun x => ∫ U, T U * limitValue l τ k N x U ∂prior N) atTop (band N V L B) := by
  have h := ((g N).1 L B u w).1
  have cp : 0 < |C₀|+1 := by positivity
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ (div_pos he cp)] with n hn x hx
  have eq := tendsto_nhds_unique ((g N).2 x hx.2.1 hx.2.2 |>.2.2 T r ⟨C₀,y⟩)
    (observed_probe (h.tendsto_at hx) r y)
  have hd := hn x hx
  rw [dist_eq_norm] at hd ⊢
  rw [eq,normalized_density]
  exact (probe_continuity r (fun z => (y z).trans ((le_abs_self C₀).trans (lt_add_one _).le))
    (observedLimit l τ k N x) (observedDensity l τ k n x N)).trans_lt ((lt_div_iff₀' cp).mp hd)

#print axioms compact
#print axioms uniform

end YMCS.Resolved
