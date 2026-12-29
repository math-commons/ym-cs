import StripCutWordBandEventL2WilsonDispTwistBlockIterated
/-! Lift any measurable one-slice expectation at level zero to unnormalized Wilson mass. -/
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
variable {A B M : ℕ} {s : ℝ}

theorem lift (g : 0 ≤ β) (m n : ℕ) {f : SliceSpace A B → ℝ} (h : Measurable f) :
    (∫ X, f X ∂law β 0 A B m n) =
      mass β (fun U => f (atSlice A B m n U)) / norm0 (Conditional.box A B m n) β := by
  have t := Conditional.reference g m n (measurable_id (α:=SliceSpace A B))
  rw [Conditional.marginal,Measure.map_id] at t
  rw [t,integral_map (readout_meas m n measurable_id).aemeasurable h.aestronglyMeasurable]
  have q := pure_integral β MeasurableSet.univ (fun U => f (atSlice A B m n U))
  simp only [setIntegral_univ,Conditional.weight,div_mul_eq_mul_div,integral_div] at q
  refine q.trans ?_
  unfold mass
  apply congrArg (fun z : ℝ => z / norm0 (Conditional.box A B m n) β)
  apply integral_congr_ae
  filter_upwards with U
  exact mul_comm _ _

lemma remark (h : ℕ) (x : Plane.Base (dim 1 A A)) (o : Fin 2) (d n M : ℕ) (s : ℝ)
    (X : Links (dim h A A)) :
    moment (N:=dim 1 A A) x o d n M s X = moment (N:=dim h A A) x o d n M s X := by
  unfold moment blockScore
  apply congrArg (fun z : ℝ => exp (s*z))
  refine sum_congr rfl fun i _ => ?_
  have a := remask (A:=A) h (advance o i x) o d n X
  have e : advance (N:=dim 1 A A) o i x = advance (N:=dim h A A) o i x := by
    rfl
  exact a.trans (congrArg (fun y => profile n (stripLoop (N:=dim h A A) y o d X)) e)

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
