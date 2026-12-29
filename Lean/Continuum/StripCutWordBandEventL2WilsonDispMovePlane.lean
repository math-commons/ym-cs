import StripCutWordBandEventL2WilsonDispOuter
import CloverTranslation
/-! The unapproximated complex density and every measurable mask can be translated together, including across the spatial seams. -/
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

def shift (z : Plane.Base N) (X : Links N) : Links N :=
  fun e => X (e.1 + z,e.2)

lemma shift_cont (z : Plane.Base N) : Continuous (shift z) :=
  continuous_pi fun _ => continuous_apply _

lemma addr_space (z x : Plane.Base N) (t : ZMod (N 2).val) :
    addr (Plane.join z 0) (Plane.join x t) = Plane.join (x+z) t := by
  change Plane.join x t + Plane.join z 0 = _
  funext i
  fin_cases i <;> simp [Plane.join]

lemma slide_links (z : Plane.Base N) (e : (N 2).val = n+1)
    (U : Field N) (i : Fin (n+1)) :
    links e (slide (Plane.join z 0) U) i = shift z (links e U i) := by
  funext a
  change U (addr (Plane.join z 0) (Plane.join a.1 (clock e i)),a.2.castSucc) = _
  rw [addr_space]
  rfl

lemma slide_expected (v : Site N) (β : ℝ) (k : ℤ) (U V : Mask (Field N))
    (e : ∀ X, U.f (slide v X) = V.f X) :
    expected β k U = expected β k V := by
  have m := slide_law v
  have t : Measurable (fun X => U.f X • density β k X) :=
    U.meas.smul (density_continuous (N:=N) β k).measurable
  unfold expected
  congr 1
  rw [← m.map_eq,integral_map m.measurable.aemeasurable]
  · rw [m.map_eq]
    simp only [e,Marked.density_slide]
  rw [m.map_eq]
  exact t.aestronglyMeasurable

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
