import StripCutWordBandEventL2WilsonDispTwistRow
/-! The deformation rotates the desired long side, and every spatial walk on disjoint base edges remains unchanged. -/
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
variable {l : ℕ} (e : (N 2).val = l+1) (t : Fin (l+1)) (x : Plane.Base N) (o : Fin 2)

lemma row_along (U : Field N) (m : ℕ) :
    walk (links e U t) o x m = along (row e t x o) U m := by
  induction m with
  | zero => rfl
  | succ m h => rw [walk,along,h]; rfl

lemma main_side (h : m < (N o.castSucc).val) (V : SU) (U : Field N) :
    walk (links e (bend (row e t x o) V m U) t) o x m =
      V^m * walk (links e U t) o x m := by
  rw [row_along,row_along,along_bend (row_simple e t x o h) V U le_rfl]

lemma away_side (y : Plane.Base N) (a : Fin 2)
    (h : Disjoint (side x o m) (side y a n)) (V : SU) (U : Field N) :
    walk (links e (bend (row e t x o) V m U) t) a y n =
      walk (links e U t) a y n := by
  rw [row_along,row_along]
  refine along_eq fun j w => bend_away V U (fun i l v => ?_)
  have b := (Plane.point e).injective (show Plane.point e (Rectangle.advance o i x,t) =
    Plane.point e (Rectangle.advance a j y,t) from congrArg Prod.fst v)
  have z : lineEdge x o i = lineEdge y a j :=
    Prod.ext (Prod.mk.inj b).1 (Fin.ext (congrArg (fun f : Site N × Axis => f.2.val) v))
  exact Finset.disjoint_left.mp h (mem_image.mpr ⟨i,mem_range.mpr l,z⟩)
    (mem_image.mpr ⟨j,mem_range.mpr w,rfl⟩)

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
