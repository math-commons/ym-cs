import SignedFiveNormalize
/-! Simultaneous numerator, denominator, conditioned observable and distribution estimates. -/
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


variable {v B u : ℝ}

structure LocalCut (N : Shape) (β : ℝ) (k : ℤ) (r m : ℕ) (v u : ℝ) : Prop where
  small : ‖removed β k N m v‖ ≤ u
  mass : 1/2 ≤ ‖retained β k m v (fun _ : Field N => 1) / Z N β k‖
  discard : ∀ F : Field N → ℂ, Box r F → ‖expectation β k (cutTest m v F)‖ ≤ u
  change : ∀ F : Field N → ℂ, Box r F →
    ‖afterCut β k m v F - expectation β k F‖ ≤ 6*u
  laws : ∀ (ι : Type) [Fintype ι] (f : ι → Field N → ℂ), Measurement r f →
    ∑ j, ‖afterCut β k m v (f j) - expectation β k (f j)‖ ≤ 6*u

lemma ActionTail.keep (z : ActionTail k β B N r) (a : m+1 ≤ r) (p : 0 ≤ β)
    (x : ∀ F : Field N → ℂ, Box r F → ‖expectation β k F‖ ≤ 2)
    (d : Real.exp (B*((r:ℝ)+1)^3 - β*v/16) ≤ u) (b : u ≤ 1/2) :
    LocalCut N β k r m v u := by
  have w := (z.loss a v).trans d
  have e : ‖removed β k N m v‖ ≤ 1/2 := w.trans b
  have c (F : Field N → ℂ) (h : Box r F) :
      ‖expectation β k (cutTest m v F)‖ ≤ u :=
    (z m (by omega) _ (h.cut a v) v (cut_rare _ _ _)).trans d
  refine ⟨w,by rw [retained_fraction p]; exact fraction_large e,c,?_,?_⟩
  · intro F h
    rw [normalize_cut p k m v h]
    refine (one_quotient _ _ _ e).trans ?_
    linarith only [c F h,mul_le_mul_of_nonneg_right (x F h) (norm_nonneg (removed β k N m v)),w]
  intro I _ f h
  have g : ∑ j, ‖expectation β k (f j)‖ ≤ 2 := by
    rw [← h.align_norm]
    exact x _ (h.combine_box (fun _ => align_bound _))
  simp only [normalize_cut p k m v (h.labs _)]
  exact sum_quotient _ _ _ w b g ((z.lost a v h).trans d)

end YMCS.Marked.Shell.LocalPhase
end
