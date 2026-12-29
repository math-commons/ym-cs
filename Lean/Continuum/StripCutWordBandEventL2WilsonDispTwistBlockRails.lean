import StripCutWordBandEventL2WilsonDispTwistBlockDomination
/-! A bend at the first rail fixes the holonomy of every later strip short of wraparound. -/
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

variable {l : ℕ} (e : (N 2).val = l+1) (t : Fin (l+1)) (x : Plane.Base N) (o : Fin 2)

lemma further (x : Plane.Base N) (o : Fin 2) (m n : ℕ) :
    advance o n (advance o m x) = advance o (m+n) x := by
  fin_cases o <;> simp [advance_x,advance_y,add_assoc]

theorem later (p : 0 < m) (q : m+1 < (N o.castSucc).val) (V : SU) (U : Field N) (d : ℕ) :
    stripLoop (advance o m x) o d
      (links e (bend (row e t x (Rectangle.across o)) V d U) t) =
    stripLoop (advance o m x) o d (links e U t) := by
  fin_cases o
  · change loop (links e (bend (row e t x 1) V d U) t) (advance 0 m x) 1 d =
      loop (links e U t) (advance 0 m x) 1 d
    have a : m+1 < (N 0).val := q
    rw [loop,loop,further,away_side e t x 1 _ 0 (perpendicular _ _ _ _).symm,
      away_side e t x 1 _ 1 (vertical x d (Nat.succ_pos m) a),
      away_side e t x 1 _ 0 (perpendicular _ _ _ _).symm,
      away_side e t x 1 _ 1 (vertical x d p (by omega))]
  change loop (links e (bend (row e t x 0) V d U) t) (advance 1 m x) d 1 =
    loop (links e U t) (advance 1 m x) d 1
  have a : m+1 < (N 1).val := q
  rw [loop,loop,further,away_side e t x 0 _ 0 (horizontal x d p (by omega)),
    away_side e t x 0 _ 1 (perpendicular _ _ _ _),
    away_side e t x 0 _ 0 (horizontal x d (Nat.succ_pos m) a),
    away_side e t x 0 _ 1 (perpendicular _ _ _ _)]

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
