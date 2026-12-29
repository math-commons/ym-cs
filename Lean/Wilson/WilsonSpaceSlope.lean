import WilsonSpaceClosure
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
/-!
# The generator quadratic form as an ordinary derivative in Euclidean time
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)

variable [CompleteSpace E]

open scoped Interval
variable {x y a b : E}

variable {s t : ℝ} {p : ℕ}


def lag (W : ℕ → ℕ → ℝ → ℂ) (p : ℕ) (t : ℝ) := (W p p (1/2+t)).re - 1

def rate (φ : Point → E) (p : ℕ) (t : ℝ) :=
  (⟪state φ p (t/2:ℝ),deriv (state φ p) (t/2:ℝ)⟫_ℂ).re

lemma half_lag (h : t ∈ interval) : ((t/2:ℝ):ℂ) ∈ zone := by
  change ((t/2:ℝ):ℂ).re ∈ Set.Ioo (-(1/4):ℝ) (1/4)
  rw [Complex.ofReal_re]
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

include u in
theorem slope (p : ℕ) (h : t ∈ interval) :
    HasDerivAt (lag W p) (rate φ p t) t := by
  let z : ℂ := ((t/2:ℝ):ℂ)
  have hz : z ∈ zone := half_lag h
  have d := (u.analytic p z hz).differentiableAt.hasDerivAt
  have a : (t:ℂ) - z = z := by unfold z; push_cast; ring
  have r := (innerSL ℂ (state φ p z)).hasFDerivAt.comp_hasDerivAt z d
  have b : HasDerivAt (fun y : ℂ => ⟪state φ p z,state φ p y⟫_ℂ)
      ⟪state φ p z,deriv (state φ p) z⟫_ℂ ((t:ℂ)-z) := by rw [a]; exact r
  have k := (b.comp_sub_const (t:ℂ) z).real_of_complex
  refine k.congr_of_eventuallyEq ?_
  have j : ContinuousAt (fun s : ℝ => (s:ℂ)-z) t := by fun_prop
  have m : (t:ℂ)-z ∈ zone := a.symm ▸ hz
  filter_upwards [isOpen_Ioo.eventually_mem h,j.preimage_mem_nhds (zone_open.mem_nhds m)]
    with s q w
  change (W p p (1/2+s)).re - 1 = (⟪state φ p z,state φ p ((s:ℂ)-z)⟫_ℂ).re
  have v : conj z = z := Complex.conj_ofReal _
  rw [u.entry hz w,v,sub_add_cancel,kernel_on_real g c _ _ q,Complex.sub_re,Complex.one_re]

#print axioms half_lag
#print axioms slope
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
