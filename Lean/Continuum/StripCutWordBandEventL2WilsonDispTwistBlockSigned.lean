import StripCutWordBandEventL2WilsonDispTwistBlockBudget
/-! A continuous group-valued observation at one time reads the normalized signed spacetime density. -/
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
namespace Block
variable {k : ℤ}

open Conditional
variable {L : Field N → SU} {p : ℕ → Site N × Axis} {a : Axis}
variable {A B : ℕ} {q : SliceSpace A B → SU} {V : SU}

def rho (β : ℝ) (k : ℤ) (U : Field N) := (Torus.density β k U / Torus.Z N β k).re
lemma rho_cont (N : Shape) (β : ℝ) (k : ℤ) :
    Continuous (rho (N:=N) β k) :=
  Complex.continuous_re.comp ((density_continuous β k).div_const _)

lemma rho_split (β : ℝ) (k : ℤ) (U : Field N) :
    rho β k U = Conditional.weight β U * realTilt β k U := by
  rw [rho,← scale_tilt,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

def readProfile (β : ℝ) (k : ℤ) (L : Field N → SU) (n : ℕ) (Q : SU) :=
  ∫ U, profile n (Q * L U) * rho β k U ∂prior N

lemma spatial_value (g : 0 ≤ β) (k : ℤ) (m n : ℕ) (f : SliceTest A B)
    (c : Continuous f.f) :
    (∫ X, f.f X ∂law β k A B m n) =
      ∫ U, f.f (atSlice A B m n U) * rho β k U ∂prior (Conditional.box A B m n) := by
  let H := Conditional.box A B m n
  have t : Continuous (fun U => f.f (atSlice A B m n U) • Torus.density β k U) :=
    (c.comp (slice_cont _ _ _ _)).smul (density_continuous β k)
  have h := (t.div_const (Torus.Z H β k)).integrable_of_hasCompactSupport (μ:=prior H)
    (.of_compactSpace _)
  rw [← on_slice g,marked,entryWord,expected,← integral_div]
  simp only [single_read]
  refine (integral_re h).symm.trans ?_
  refine integral_congr_ae (.of_forall fun U => ?_)
  change (f.f (atSlice A B m n U) • Torus.density β k U / Torus.Z H β k).re = _
  simp only [rho,Complex.real_smul,mul_div_assoc,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rfl

end Block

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
