import StripCutWordBandEventL2WilsonDispTwistPath
import StripCutWordBandEventL2WilsonDispTwistCompare
/-! A strip based at an arbitrary vertex has a mobile representative in either orientation with the same half trace. -/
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

def basedStrip (d : ℕ) (X : Links N) :=
  if o = 0 then (loop X x 1 d)⁻¹ else loop X x d 1

lemma based_trace (X : Links N) (d : ℕ) :
    halfTrace (basedStrip x o d X) = halfTrace (stripLoop x o d X) := by
  unfold basedStrip stripLoop
  split
  · exact trace_inv _
  rfl

lemma based_cont (d : ℕ) : Continuous (basedStrip x o d) := by
  unfold basedStrip
  by_cases p : o = 0
  · simp only [if_pos p]
    exact (loop_cont _ _ _).inv
  simp only [if_neg p]
  exact loop_cont _ _ _

theorem strip_mobile (z : ∀ i, 1 < (N i).val) (q : d < (N (Rectangle.across o).castSucc).val) :
    mobile (row e t x (Rectangle.across o)) d (fun U => basedStrip x o d (links e U t)) := by
  intro V U
  fin_cases o
  · change (loop (links e (bend (row e t x 1) V d U) t) x 1 d)⁻¹ =
      V^d * (loop (links e U t) x 1 d)⁻¹
    rw [loop,loop,main_side e t x 1 q,away_side e t x 1 x 0 (perpendicular _ _ _ _).symm,
      away_side e t x 1 _ 1 (vertical _ _ (by decide) (z 0)),
      away_side e t x 1 _ 0 (perpendicular _ _ _ _).symm]
    group
  change loop (links e (bend (row e t x 0) V d U) t) x d 1 =
    V^d * loop (links e U t) x d 1
  rw [loop,loop,main_side e t x 0 q,away_side e t x 0 _ 1 (perpendicular _ _ _ _),
    away_side e t x 0 _ 1 (perpendicular _ _ _ _),
    away_side e t x 0 _ 0 (horizontal _ _ (by decide) (z 1))]
  group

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
