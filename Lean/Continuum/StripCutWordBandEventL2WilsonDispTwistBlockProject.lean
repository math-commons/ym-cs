import StripCutWordBandEventL2WilsonDispTwistBlockPrices
/-! For the real-valued sum alone the entropy and localized second moment must grow. -/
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
variable {A B M : ℕ} {u r : ℝ} {q : SliceSpace A B → Y} {S : Set Y}

def pass (M : ℕ) (u : ℝ) := Set.Ici ((M:ℝ)*u)

theorem processed (g : 0 ≤ β) (k : ℤ) (l m : ℕ) (x : Plane.Base (dim 1 A A))
    (o : Fin 2) (b : 0 ≤ r)
    (h : Separated (law β 0 A A l m) (law β k A A l m) (event x o d n M u) u r M) :
    let f := blockScore x o d n M
    Costs β k (Conditional.readout l m f) ((law β 0 A A l m).map f) ((law β k A A l m).map f)
      (pass M u) u r M := by
  intro f
  have y : Measurable f := (score_cont _ _ _ _ _).measurable
  refine prices g k l m y b ?_
  exact Separated.push (q:=f) (V:=pass M u) h y measurableSet_Ici

theorem whole (g : 0 ≤ β) (k : ℤ) (l m : ℕ) (b : 0 ≤ r) {S : Set (SliceSpace A B)}
    (h : Separated (law β 0 A B l m) (law β k A B l m) S u r M)
    :
    Costs β k (atSlice A B l m) (law β 0 A B l m) (law β k A B l m) S u r M := by
  have e (j : ℤ) : Conditional.marginal β j l m (id : SliceSpace A B → SliceSpace A B) =
      law β j A B l m := Measure.map_id
  have t := prices g k l m (measurable_id (α:=SliceSpace A B)) b
    (S:=S) (M:=M) (u:=u) (by rw [e,e]; exact h)
  rw [e,e] at t
  exact t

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
