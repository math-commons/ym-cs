import StripCutWordBandEventL2WilsonDispTwistStrip
/-! A single insertion against the level-zero spatial law is a ratio of Wilson integrals in the original periodic field. -/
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
variable {A B : ℕ}

lemma stamp (A B m n : ℕ) : (dim (size 0 (m+1) (n+1)) A B 2).val = span 0 m n + 1 :=
  (height A B (size_pos 0 (m+1) (n+1))).trans (length_eq 0 m n)

def level (m n : ℕ) : Fin (span 0 m n + 1) := ⟨0+1+n+1+(0-0),by unfold span; omega⟩

theorem single_read (f : SliceTest A B) (m n : ℕ)
    (U : Field (dim (size 0 (m+1) (n+1)) A B)) :
    (wordMask (single A B f) (blank A B 0) m n).f U =
      f.f (Plane.links (N:=dim (size 0 (m+1) (n+1)) A B) (stamp A B m n) U (level m n)) := by
  unfold wordMask
  simp only [positions,blank,Mask.empty,prod_const_one,one_mul,single]
  rw [Fin.prod_univ_succ]
  simp only [Finset.univ_eq_empty,prod_empty,mul_one]
  rfl

theorem slice_law (g : 0 ≤ β) (f : SliceTest A B) (m n : ℕ) :
    (∫ X, f.f X ∂law β 0 A B m n) =
      mass β (fun U => f.f (Plane.links (N:=dim (size 0 (m+1) (n+1)) A B) (stamp A B m n) U (level m n))) /
        ∫ U, Torus.gauge β U ∂prior (dim (size 0 (m+1) (n+1)) A B) := by
  rw [← on_slice g,marked,entryWord,zero_expected]
  have e := funext (single_read f m n)
  rw [e]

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
