import TwinCircle
/-!
# Every link lies on one of the circles, including both central links
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step

variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Marked.FiniteLevel.Depth
variable {j m : ℕ} {S : ℝ}

namespace Arc
open Matrix
variable {a b c t u : ℝ}

lemma axis_exists {b c d x : ℝ} (e : b^2+c^2+d^2=x^2) :
    ∃ p : Direction, p.b*x=b ∧ p.c*x=c ∧ p.d*x=d := by
  by_cases h : x = 0
  · subst x
    have hb : b = 0 := by nlinarith
    have hc : c = 0 := by nlinarith
    have hd : d = 0 := by nlinarith
    exact ⟨⟨1,0,0,by norm_num⟩,by simp [hb,hc,hd]⟩
  have z : (b/x)^2+(c/x)^2+(d/x)^2=1 := by
    rw [div_pow,div_pow,div_pow,← add_div,← add_div,e,div_self (pow_ne_zero _ h)]
  refine ⟨⟨_,_,_,z⟩,div_mul_cancel₀ _ h,div_mul_cancel₀ _ h,div_mul_cancel₀ _ h⟩

lemma polar (g : SU) : ∃ (p : Direction) (t : ℝ), 0 ≤ t ∧ t ≤ π ∧ g = circle p t := by
  let t := Real.arccos (g.val 0 0).re
  have a := abs_le.mp ((Complex.abs_re_le_norm _).trans (entry_le g.property 0 0))
  have h : cos t = (g.val 0 0).re := Real.cos_arccos a.1 a.2
  have e : (g.val 0 0).im^2 + (g.val 0 1).re^2 + (g.val 0 1).im^2 = (sin t)^2 := by
    have v := (mem_specialUnitaryGroup_iff.mp g.property).2
    rw [quaternion_det (quaternion g),← Complex.ofReal_one,Complex.ofReal_inj] at v
    simp only [Complex.normSq_apply] at v
    have r := Real.sin_sq_add_cos_sq t
    rw [h] at r
    linarith only [v,r]
  obtain ⟨p,u,v,w⟩ := axis_exists e
  refine ⟨p,t,Real.arccos_nonneg _,Real.arccos_le_pi _,?_⟩
  apply unique
  · exact Complex.ext h.symm u.symm
  exact Complex.ext v.symm w.symm

theorem roots (g : SU) (hn : 0 < n) :
    ∃ h : SU, h^n = g ∧ defect h ≤ π^2/(2*(n:ℝ)^2) := by
  obtain ⟨p,t,r,a,rfl⟩ := polar g
  refine ⟨circle p (t/n),?_,(price _ _).trans ?_⟩
  · rw [pow,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]
  rw [div_pow,div_div, mul_comm _ (2:ℝ)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ r a 2) (by positivity)

#print axioms roots

end Arc

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
