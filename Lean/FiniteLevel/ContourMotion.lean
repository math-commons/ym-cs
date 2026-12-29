import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
/-!
# One local compactly supported complex displacement in a real angular coordinate
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour

open MeasureTheory Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

structure Shift (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] where
  K : Set E
  compact : IsCompact K
  χ : E → ℝ
  grad : E → E →L[ℝ] ℝ
  smooth : ∀ w, HasFDerivAt χ (grad w) w
  cont : Continuous grad
  vanish : ∀ w ∉ K, χ w = 0
  embed : E →L[ℝ] F
  u : E
  v : E

namespace Shift
variable (p : Shift E F)

def q : F := p.embed p.u + Complex.I • p.embed p.v

def motion (s : ℝ) (w : E) := p.embed w + p.χ w • (s • p.q)

def slope (w : E) : ℂ := p.grad w p.u + Complex.I * p.grad w p.v

def J (s : ℝ) (w : E) : ℂ := 1 + s*p.slope w

lemma contχ : Continuous p.χ := continuous_iff_continuousAt.mpr fun x =>
  (p.smooth x).continuousAt

lemma contMotion : Continuous (fun a : ℝ × E => p.motion a.1 a.2) :=
  (p.embed.continuous.comp continuous_snd).add
    ((p.contχ.comp continuous_snd).smul (continuous_fst.smul continuous_const))

lemma contSlope : Continuous p.slope :=
  (Complex.continuous_ofReal.comp (p.cont.clm_apply continuous_const)).add
    (continuous_const.mul (Complex.continuous_ofReal.comp (p.cont.clm_apply continuous_const)))

lemma off (w : E) (h : w ∉ p.K) : p.grad w = 0 := by
  have he : p.χ =ᶠ[𝓝 w] fun _ => 0 :=
    (p.compact.isClosed.isOpen_compl.eventually_mem h).mono fun y hy => p.vanish y hy
  exact (p.smooth w).unique ((hasFDerivAt_const (0 : ℝ) w).congr_of_eventuallyEq he)

def box := (Icc (-1 : ℝ) 2) ×ˢ p.K

structure Density where
  f : F → ℂ
  D : F → F →L[ℂ] ℂ
  has : ∀ (s : ℝ) (w : E), (s,w) ∈ p.box →
    HasFDerivAt f (D (p.motion s w)) (p.motion s w)
  cont : ContinuousOn (fun a : ℝ × E => D (p.motion a.1 a.2)) p.box

namespace Density
variable {p : Shift E F} (f : p.Density)

def pull (s : ℝ) (w : E) := f.f (p.motion s w) * p.J s w

def flux (s : ℝ) (w : E) := p.χ w • f.f (p.motion s w)

def directional (s : ℝ) (w d : E) : ℂ :=
  (p.grad w d) • f.f (p.motion s w) + p.χ w •
    (f.D (p.motion s w) (p.embed d + (p.grad w d) • (s • p.q)))

lemma line (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 2) (w d : E) :
    HasLineDerivAt ℝ (f.flux s) (f.directional s w d) w d := by
  by_cases hw : w ∈ p.K
  · have h := ((f.has s w ⟨hs,hw⟩).restrictScalars ℝ).comp w
      (p.embed.hasFDerivAt.add ((p.smooth w).smul_const (s • p.q)))
    have h' := ((p.smooth w).smul h).hasLineDerivAt d
    simpa only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.coe_restrictScalars', add_comm (p.χ w • _ : ℂ)]
      using! h'
  · have he : f.flux s =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [p.compact.isClosed.isOpen_compl.eventually_mem hw] with y hy
      simp [flux, p.vanish y hy]
    have h := ((hasFDerivAt_const (0 : ℂ) w (𝕜 := ℝ)).congr_of_eventuallyEq he).hasLineDerivAt d
    simpa [directional,p.off w hw,p.vanish w hw] using h

end Density
end Shift

#print axioms Shift.off
#print axioms Shift.Density.line

end YMCS.Contour
