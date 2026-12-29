import LevelBendSweep
/-!
# Holomorphic restrictions to individual translated coordinates
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Bend
open YMCS.Contour
variable {ι E F : Type} [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {i : ι} {K : Set E} {p : ι → Shift E F} {A : (ι → F) → ℂ}
    {s : Finset ι} {x : ι → E}
def cut (A : (ι → F) → ℂ) (y : ι → F) (i : ι) (v : F) := A (Function.update y i v)

variable [Fintype ι]

lemma cut_analytic {y : ι → F} {v : F} (i : ι)
    (h : AnalyticAt ℂ A (Function.update y i v)) : AnalyticAt ℂ (cut A y i) v := by
  have a : AnalyticAt ℂ (fun u => Function.update y i u) v := by
    apply analyticAt_pi_iff.mpr
    intro j
    by_cases e : j = i
    · subst j
      simp only [Function.update_self]
      exact analyticAt_id
    simp only [Function.update_of_ne e]
    exact analyticAt_const
  exact h.comp a

theorem regular (h : ∀ z ∈ sweep p K, AnalyticAt ℂ A z) (s : Finset ι) (i : ι)
    (eq : (p i).K = K) (x : ι → E) (hx : ∀ j, j ≠ i → x j ∈ K) :
    ∃ d : (p i).Density, d.f = cut A (point p s x) i := by
  let B := cut A (point p s x) i
  have a (r : ℝ) (w : E) (z : (r,w) ∈ (p i).box) :
      AnalyticAt ℂ B ((p i).motion r w) := by
    apply cut_analytic
    apply h
    intro j
    by_cases he : j = i
    · subst j
      exact ⟨r,z.1,w,eq ▸ z.2,Function.update_self ..⟩
    rw [Function.update_of_ne he]
    by_cases gj : j ∈ s
    · exact ⟨1,by constructor <;> norm_num,x j,hx j he,if_pos gj⟩
    exact ⟨0,by constructor <;> norm_num,x j,hx j he,by simp [point,gj,Shift.motion]⟩
  refine ⟨⟨B,fderiv ℂ B,fun r w z => (a r w z).differentiableAt.hasFDerivAt,?_⟩,rfl⟩
  exact fun y hy => ((a y.1 y.2 hy).fderiv.continuousAt.comp
    (f:=fun b : ℝ × E => (p i).motion b.1 b.2) (p i).contMotion.continuousAt).continuousWithinAt

#print axioms regular

end Bend

end YMCS.Level.PureGuard
