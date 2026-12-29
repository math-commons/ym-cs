import StripCutWordBandEventL2WilsonDispTwistCondProject
/-! The projection error pays precisely for the local loss in the second moment. -/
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
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
namespace Conditional
variable {k : ℤ}

variable {X : Type} {m₁ m₂ : MeasurableSpace X} [mX : MeasurableSpace X]
variable {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
variable {S : Set X}

theorem orthogonal (h : m₁ ≤ mX) (a : MemLp f 2 μ) (s : MeasurableSet[m₁] S) :
    power μ f S = power μ (μ[f | m₁]) S + power μ (f - μ[f | m₁]) S := by
  have b : MemLp (μ[f | m₁]) 2 μ := a.condExp (by norm_num)
  have c : Integrable (fun x => μ[f | m₁] x * f x) μ := b.integrable_mul a
  have e : (fun x => (f - μ[f | m₁]) x ^ 2) =
      fun x => (f x ^ 2 + μ[f | m₁] x ^ 2) - 2 * (μ[f | m₁] x * f x) := by
    ext x
    simp only [Pi.sub_apply]
    ring
  have u : Integrable (fun x => f x ^ 2 + μ[f | m₁] x ^ 2) μ := a.integrable_sq.add b.integrable_sq
  unfold power
  rw [e,integral_sub u.integrableOn
    (c.const_mul 2).integrableOn,integral_add a.integrable_sq.integrableOn
    b.integrable_sq.integrableOn,integral_const_mul,cross_term h a s,power]
  ring

theorem nested (l : m₁ ≤ m₂) (h : m₂ ≤ mX) (a : MemLp f 2 μ) (s : MeasurableSet[m₁] S) :
    power μ (μ[f | m₂]) S = power μ (μ[f | m₁]) S +
      power μ (μ[f | m₂] - μ[f | m₁]) S := by
  have t := condExp_condExp_of_le (μ:=μ) (f:=f) l h
  rw [orthogonal (l.trans h) (a.condExp (by norm_num)) s]
  congr 1
  · exact integral_congr_ae (ae_restrict_of_ae (t.mono fun x e => congrArg (· ^ 2) e))
  · exact integral_congr_ae (ae_restrict_of_ae
      (t.mono fun x e => congrArg (fun z => (μ[f | m₂] x - z) ^ 2) e))

end Conditional

end Twist

end Dispersion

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
