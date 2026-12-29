import StripCutWordBandEventL2WilsonDispOuter
/-! Two detours in the same direction differ by an ordinary strip starting at the nearer endpoint. -/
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
namespace Spatial
open Rigid Rectangle
variable {β : ℝ} {A B : ℕ}

lemma side_advance (x : Plane.Base N) (a : Fin 2) (m : ℕ) :
    Plane.δ a (advance (across a) m x) = advance (across a) m (Plane.δ a x) :=
  offsite_comm x a m true

lemma forward_join (X : Links N) (x : Plane.Base N) (a : Fin 2) (j d : ℕ) :
    let y := advance (across a) j x
    let L := walk X (across a) x j
    detour X x a j true * (detour X x a (j+d) true)⁻¹ =
      L * thin X y a d * L⁻¹ := by
  simp only [thin,detour,leg,offsite,ite_true]
  rw [side_advance,join_walk,join_walk,join_shift]
  group

lemma forward_trace (X : Links N) (x : Plane.Base N) (a : Fin 2) (j d : ℕ) :
    halfTrace ((detour X x a (j+d) true)⁻¹ * detour X x a j true) =
      halfTrace (thin X (advance (across a) j x) a d) := by
  have h (A B : SU) : halfTrace (A*B) = halfTrace (B*A) := by
    rw [halfTrace,halfTrace,su_cyclic]
  rw [h,forward_join]
  exact half_conj _ _

end Spatial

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
