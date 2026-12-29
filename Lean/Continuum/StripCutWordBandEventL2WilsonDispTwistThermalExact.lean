import StripCutWordBandEventL2WilsonDispTwistThermalAverage
/-! The signed one-slice law is the Haar average of the original real density over complementary coordinates. -/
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
namespace Thermal
open Conditional Block Fisher
variable {k : ℤ}

variable {A B l : ℕ}
variable {F : Space A B m l → ℝ}

def exactSlice (β : ℝ) (k : ℤ) (A B m l : ℕ) : SliceSpace A B → ℝ :=
  avg (A:=A) (B:=B) (m:=m) (l:=l) (Block.rho β k)

lemma exact_cont (β : ℝ) (k : ℤ) (A B m l : ℕ) : Continuous (exactSlice β k A B m l) :=
  avg_cont (rho_cont _ _ _)

def canonical (β : ℝ) (k : ℤ) (A B m l : ℕ) :=
  exactSlice β k A B m l ∘ atSlice A B m l

lemma canonical_cont (β : ℝ) (k : ℤ) (A B m l : ℕ) :
    Continuous (canonical β k A B m l) := (exact_cont _ _ _ _ _ _).comp (slice_cont _ _ _ _)

theorem canonical_eval (β : ℝ) (k : ℤ) (m l : ℕ) (f : SliceTest A B) :
    (∫ U, f.f (atSlice A B m l U) * canonical β k A B m l U
        ∂prior (Conditional.box A B m l)) = marked β k f m l := by
  refine (average_read (A:=A) (B:=B) (m:=m) (l:=l) (rho_cont _ β k) f).symm.trans ?_
  let D := Conditional.box A B m l
  let w := wordMask (single A B f) (blank A B 0) m l
  have h := (w.int (μ:=prior D) (density_continuous β k)).div_const (Torus.Z D β k)
  rw [marked,entryWord,expected,← integral_div]
  refine Eq.trans ?_ (integral_re h)
  refine integral_congr_ae (.of_forall fun U => ?_)
  dsimp only [w]
  rw [single_read]
  change _ = (f.f (atSlice A B m l U) • Torus.density β k U / Torus.Z D β k).re
  simp only [Block.rho,Complex.real_smul,mul_div_assoc,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  rfl

end Thermal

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
