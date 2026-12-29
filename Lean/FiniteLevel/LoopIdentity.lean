import LoopMandelstam
/-!
# When the limiting Wilson trace is one in mean, the operator is the identity
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open Bridge
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut

variable {W : ℕ → Shape} {β : ℕ → ℝ} {l : ℕ}
variable {C : ∀ j, ℕ → Spatial (W j)} {P : ProbabilityMeasure TraceBox} {φ : ℕ → ℕ}


lemma Converges.one_ae (t : Converges β l C φ P) {i : ℕ}
    (h : Tendsto (fun j => expectation (β j) l (C j i).value) atTop (𝓝 1)) :
    ∀ᵐ v ∂(P : Measure TraceBox), observe i v = 1 := by
  have z := t.2 (observe i) (observe_cont i)
  simp only [observe_value] at z
  have m := tendsto_nhds_unique z (h.comp t.1.tendsto_atTop)
  have hi : Integrable (fun v : TraceBox => (v i).val) (P : Measure TraceBox) :=
    (continuous_apply i).subtype_val.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs : (∫ v, (v i).val ∂(P : Measure TraceBox)) = 1 := by
    unfold observe at m
    rwa [integral_complex_ofReal,Complex.ofReal_eq_one] at m
  have u : (∫ v, 1 - (v i).val ∂(P : Measure TraceBox)) = 0 := by
    rw [integral_sub (integrable_const _) hi,hs]
    simp
  have r := (integral_eq_zero_iff_of_nonneg
    (f:=fun v : TraceBox => 1 - (v i).val) (fun v => sub_nonneg.mpr (v i).property.2)
    ((integrable_const _).sub hi)).mp u
  filter_upwards [r] with v q
  exact Complex.ofReal_eq_one.mpr (sub_eq_zero.mp q).symm

theorem Converges.identity (t : Converges β l C φ P) {i : ℕ}
    (h : Tendsto (fun j => expectation (β j) l (C j i).value) atTop (𝓝 1)) :
    Joint.operator P i = 1 := by
  apply ContinuousLinearMap.ext
  intro g
  apply Lp.ext
  rw [one_apply_eq_self]
  filter_upwards [t.one_ae h,Joint.apply_ae P i g] with v a b
  rw [b,a,one_mul]

theorem Converges.microscopic (t : Converges β l C φ P) (h : Refinement W β) (i L : ℕ)
    (bound : ∀ᶠ j in atTop, (C j i).word.length ≤ L)
    (bal : ∀ᶠ j in atTop, (C j i).balanced) : Joint.operator P i = 1 :=
  t.identity (WilsonLoop.microscopic h l (fun j => C j i) L bound bal)

#print axioms Converges.one_ae
#print axioms Converges.identity
#print axioms Converges.microscopic

end YMCS.Torus.WilsonLoop
