import ObservedContinuous

/-!
# The fixed observation theorem at arbitrary integer level
-/

set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Cells Comparison Real

variable {M N : Shape} {l : ℕ+} {k : ℤ} {n j : ℕ} {F τ a V : ℝ}
open Slice

lemma ObservedBands.pointwise_consistent (g : ObservedBands l τ k V) (ha : 0 < a)
    (s : F ∈ ObservationWindow a V M) (U : Field M) :
    limitValue l τ k M F U = (Cut.whole l M).applyK (max (F/τ) 0)
      (limitValue l τ k (fine l M) (l.val*F)) U := by
  have h : l.val*F ∈ ObservationWindow a V (fine l M) :=
    ⟨mul_pos (by positivity) s.1,enlarge_window s.2 l⟩
  rw [limitValue,Cut.applyK,Cut.applyK]
  apply integral_congr_ae
  filter_upwards [g.representative ha h] with W w
  rw [w]

def ObservedTheory (l : ℕ+) (τ : ℝ) (k : ℤ) (V : ℝ) :=
  ∀ a : ℝ, 0 < a → ∀ M : Shape,
    TendstoUniformlyOn (fun n F => observedDensity l τ k n F M)
      (observedLimit l τ k M) atTop (ObservationWindow a V M) ∧
    TendstoUniformlyOn (fun n x => observedValue l τ k n M x.1 x.2)
      (fun x => limitValue l τ k M x.1 x.2) atTop (ObservationDomain a V M) ∧
    ContinuousOn (fun x => limitValue l τ k M x.1 x.2) (ObservationDomain a V M) ∧
    ∀ F ∈ ObservationWindow a V M,
      (∫ U, limitValue l τ k M F U ∂prior M) = 1 ∧
      (∀ U, limitValue l τ k M F U = (Cut.whole l M).applyK (max (F/τ) 0)
        (limitValue l τ k (fine l M) (l.val*F)) U) ∧
      ∀ f : Field M → ℂ, Measurable f → (∃ C : ℝ, ∀ U, ‖f U‖ ≤ C) →
        Tendsto (fun n => (observed l τ k n F M).normalizedProbe f) atTop
          (𝓝 (∫ U, f U * limitValue l τ k M F U ∂prior M))

theorem ObservedBands.theory (g : ObservedBands l τ k V) (hv : 0 < V) :
    ObservedTheory l τ k V := by
  intro a ha M
  refine ⟨g.uniform ha hv M,?_,g.continuous_output ha hv M,?_⟩
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    obtain ⟨d,h⟩ := eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.mp (g.uniform_output ha hv M) _ he)
    filter_upwards [eventually_ge_atTop (d+1)] with n hn
    cases n with
    | zero => omega
    | succ j => exact h j (by omega)
  intro F s
  have v := g.representative ha s
  refine ⟨(integral_congr_ae v.symm).trans (g.normalized ha s),g.pointwise_consistent ha s,?_⟩
  rintro f m ⟨C,b⟩
  have e : (∫ U, f U * limitValue l τ k M F U ∂prior M) =
      ∫ U, f U * observedLimit l τ k M F U ∂prior M := by
    apply integral_congr_ae
    filter_upwards [v] with U h
    rw [h]
  rw [e]
  exact g.probes ha s m b

/-- The depth limit of the actual unrestricted regulated signed laws, including
all output configurations, on each compatible observation grid. The grid is
fixed in this assertion. -/
theorem fixed_observation (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ V : ℝ, 0 < V ∧ ObservedTheory l τ k V := by
  obtain ⟨L,w⟩ := actual_bands ht
  refine ⟨L,?_⟩
  intro l o hl e k
  obtain ⟨V,v,g⟩ := w l o hl e k
  exact ⟨V,v,g.theory v⟩

#print axioms ObservedBands.pointwise_consistent
#print axioms ObservedBands.theory
#print axioms fixed_observation

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
