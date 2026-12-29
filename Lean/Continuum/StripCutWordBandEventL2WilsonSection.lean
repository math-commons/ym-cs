import StripCutWordBandEventL2WilsonCoordinate
/-! A continuous choice of a diagonal group element from a real number. Clipping outside the physical interval makes the map total. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}

open Matrix

def phase (t : ℝ) : ℂ := ⟨clamp t,Real.sqrt (1-clamp t ^ 2)⟩

lemma phase_unit (t : ℝ) : Complex.normSq (phase t) = 1 := by
  have q := pow_le_pow_left₀ (abs_nonneg _) (clamp_bound t) 2
  rw [sq_abs,one_pow] at q
  rw [Complex.normSq_apply]
  change clamp t * clamp t + √(1-clamp t^2) * √(1-clamp t^2) = 1
  rw [← sq,← sq,Real.sq_sqrt (sub_nonneg.mpr q)]
  ring

def diagonal (t : ℝ) : SU :=
  ⟨pairQ (phase t,0),unit_pair _ (by simp [phase_unit])⟩

lemma diagonal_cont : Continuous diagonal := by
  have q : Continuous phase := by
    have a := clamp_cont
    have e : phase = fun t => (clamp t:ℂ) + ((√(1-clamp t^2):ℝ):ℂ)*Complex.I :=
      funext fun t => (Complex.re_add_im (phase t)).symm
    rw [e]
    fun_prop
  exact (pairQ.continuous_of_finiteDimensional.comp
    (q.prodMk continuous_const)).subtype_mk _

lemma trace_diagonal (t : ℝ) : halfTrace (diagonal t) = clamp t := by
  rw [halfTrace,trace_fin_two]
  change (phase t + conj (phase t)).re / 2 = clamp t
  rw [Complex.add_re,Complex.conj_re]
  change (clamp t + clamp t)/2 = _
  ring

def exchange : SU :=
  ⟨pairQ (0,1),unit_pair _ (by simp)⟩

lemma exchange_inv (t : ℝ) : exchange * (diagonal t)⁻¹ = diagonal t * exchange := by
  apply Subtype.ext
  change exchange.val * ((diagonal t)⁻¹).val = (diagonal t).val * exchange.val
  rw [Torus.inv_adjugate]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonal,exchange,pairQ,Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
