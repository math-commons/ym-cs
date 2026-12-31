import ParityKernelPath
/-!
# All-mode identification of the first Wilson kernel

The symmetric phase coefficient is the quadratic insertion evaluated
on the exact high lift. The cutoff used in the interacting average
is a separate operation.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
open YMCS.Curvature.Block
variable {s : PairStep 1} (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M)

theorem one_side :
    Tendsto (fun t : ℝ => observed s T (t • X) / t^2) (𝓝[≠] 0)
      (𝓝 (Wilson.quadratic _ (highField T X))) := by
  apply (Wilson.path_phase (highField T X)).congr'
  filter_upwards [(observed_path T X).filter_mono nhdsWithin_le_nhds] with t h
  rw [h]

theorem full_variation :
    Tendsto (Sparse.trial (observed s T) X) (𝓝[≠] 0)
      (𝓝 (Wilson.quadratic _ (highField T X))) := by
  have n : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_nhdsWithin_of_tendsto_nhds (by simpa using
      (continuous_neg : Continuous (fun t : ℝ => -t)).tendsto 0),
      by filter_upwards [self_mem_nhdsWithin] with t a; exact neg_ne_zero.mpr a⟩
  have a := one_side T X
  have c := (a.add (a.comp n)).div_const 2
  rw [← two_mul,mul_div_cancel_left₀ _ (two_ne_zero (α:=ℝ))] at c
  apply c.congr'
  filter_upwards with t
  simp only [Function.comp_apply,neg_smul,neg_sq,Sparse.trial]
  ring

theorem kernel_quadratic :
    wilsonKernel s T X = Wilson.quadratic (fine s.l s.M) (highField T X) :=
  (full_variation T X).limUnder_eq

theorem source_quadratic {a : PairStep.Inherited s} (v : Resolution a)
    (bare : s.laws = Laws.start _ s.β 1)
    (h : X ∈ Gibbs.box (Free s.l s.M) (v.P.δ/v.P.t)) :
    (sourceQuad v X).im = Wilson.quadratic (fine s.l s.M) (highField T X) :=
  (kernel_eq v T X bare h).symm.trans (kernel_quadratic T X)

#print axioms full_variation
#print axioms kernel_quadratic
#print axioms source_quadratic
end YMCS.Torus.ParityClover.Bare
end
