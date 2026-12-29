import StripCutWordBandEventL2WilsonDispTwistThermalKernel
/-! Embed a spatial layer as a patch of width zero, discarding the remaining Haar coordinates. -/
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

abbrev Layer (A B : ℕ) := Patch (SliceSpace A B) (Line (dim 1 A B)) 0
abbrev initial (A B : ℕ) := Bridge.Strip.base (sides (dim 1 A B)) (upright (dim 1 A B)) 0

def locate (A B m l : ℕ) (U : Field (Conditional.box A B m l)) : Layer A B :=
  (fun _ => atSlice A B m l U,1)

lemma locate_cont (A B m l : ℕ) : Continuous (locate A B m l) :=
  (continuous_pi fun _ => slice_cont A B m l).prodMk continuous_const

lemma locate_onto (A B m l : ℕ) : Surjective (locate A B m l) := by
  intro z
  let a : Plane.Ribbon (Conditional.box A B m l) (span 0 m l) := (fun _ => z.1 0,1)
  let e := stamp A B m l
  refine ⟨Plane.assemble e a,Prod.ext ?_ ?_⟩
  · funext i
    have t := congrArg (fun r => r.1 (Twist.level m l)) (Plane.restore e a)
    change atSlice A B m l (Plane.assemble e a) = z.1 i
    rw [show i = 0 by omega]
    exact t
  funext i
  exact Fin.elim0 i

lemma locate_law (A B m l : ℕ) :
    MeasurePreserving (locate A B m l) (prior (Conditional.box A B m l)) (initial A B) := by
  haveI : (sides (dim 1 A B)).IsHaarMeasure := Measure.pi.isHaarMeasure _
  haveI : (upright (dim 1 A B)).IsHaarMeasure := Measure.pi.isHaarMeasure _
  haveI : (Measure.pi (fun _ : Fin 1 => sides (dim 1 A B))).IsHaarMeasure :=
    Measure.pi.isHaarMeasure _
  haveI : (Measure.pi (fun _ : Fin 0 => upright (dim 1 A B))).IsHaarMeasure :=
    Measure.pi.isHaarMeasure _
  haveI : (initial A B).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
  haveI : (prior (Conditional.box A B m l)).IsHaarMeasure := Measure.pi.isHaarMeasure _
  apply Bridge.preserve (locate_cont _ _ _ _) rfl _ (locate_onto _ _ _ _)
  intro U V
  refine Prod.ext rfl ?_
  funext i
  exact Fin.elim0 i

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
