import StripCutWordBandEventL2WilsonDispMoveLaw
import StripCutWordBandEventL2WilsonDispMoveLoop
/-! The pushforwards of the actual spatial one-slice probability under all translated rectangular holonomies agree. -/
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

lemma map_shift {μ₀ : Measure (Links N)} (x y : Plane.Base N)
    (h : MeasurePreserving (shift (y-x)) μ₀ μ₀) (m n : ℕ) :
    μ₀.map (fun X => loop X x m n) = μ₀.map (fun X => loop X y m n) := by
  have q := Measure.map_map (loop_cont x m n).measurable h.measurable (μ:=μ₀)
  rw [h.map_eq] at q
  refine q.trans (congrArg (fun f => μ₀.map f) ?_)
  funext X
  simp only [Function.comp_apply,loop_shift,add_sub_cancel]

lemma law_loop (p : 0 ≤ β) (k : ℤ) (m n : ℕ)
    (x y : Plane.Base (dim 1 A B)) (i j : ℕ) :
    (law β k A B m n).map (fun X => loop X x i j) =
    (law β k A B m n).map (fun X => loop X y i j) :=
  map_shift x y (law_shift _ p k m n) i j

lemma law_strip (p : 0 ≤ β) (k : ℤ) (m n : ℕ)
    (x y : Plane.Base (dim 1 A B)) (o : Fin 2) (d : ℕ) :
    (law β k A B m n).map (stripLoop x o d) = (law β k A B m n).map (stripLoop y o d) := by
  unfold stripLoop
  by_cases b : o = 0
  · simpa only [b,if_true] using law_loop p k m n x y 1 d
  simpa only [b,if_false] using law_loop p k m n x y d 1

open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}


theorem same_base (w : Scales α R g L ψ φ) (k : ℤ) (a t : ℕ)
    (x y : Plane.Base (spatialShape α R (L (φ a)) (ψ t))) (o : Fin 2) (d : ℕ) :
    stripLaw g k α R (L (φ a)) (ψ t) x o d = stripLaw g k α R (L (φ a)) (ψ t) y o d :=
  law_strip (w.beta t) k _ _ x y o d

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
