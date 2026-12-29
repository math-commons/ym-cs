import StripCutWordBandEventL2WilsonDispWalk
/-! Straight base edges remain distinct below one full period. Parallel opposite sides are disjoint when the offset is strictly between zero and its period. -/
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
open Rectangle
variable {x : Plane.Base N} {e : Plane.Edge N}

lemma advance_x (x : Plane.Base N) (n : ℕ) :
    advance 0 n x = (x.1 + n,x.2) := by
  induction n with
  | zero => simp [Rectangle.advance]
  | succ n h =>
    rw [show advance 0 (n+1) x = Plane.δ 0 (advance 0 n x) from
      Function.iterate_succ_apply' _ _ _,h]
    simp [Plane.δ,add_assoc]

lemma advance_y (x : Plane.Base N) (n : ℕ) :
    advance 1 n x = (x.1,x.2 + n) := by
  induction n with
  | zero => simp [Rectangle.advance]
  | succ n h =>
    rw [show advance 1 (n+1) x = Plane.δ 1 (advance 1 n x) from
      Function.iterate_succ_apply' _ _ _,h]
    simp [Plane.δ,add_assoc]

lemma short_cast {d i j : ℕ} [NeZero d] (a : i < d) (b : j < d)
    (q : (i : ZMod d) = j) : i = j := by
  have p := congrArg ZMod.val q
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using p

lemma inject_x (x : Plane.Base N) (a : m < (N 0).val) :
    Set.InjOn (lineEdge x 0) (↑(Finset.range m)) := by
  intro i p j q h
  have d := congrArg (fun e : Plane.Edge N => e.1.1) h
  simp only [lineEdge,advance_x,add_right_inj] at d
  exact short_cast ((mem_range.mp p).trans a) ((mem_range.mp q).trans a) d

lemma inject_y (x : Plane.Base N) (a : n < (N 1).val) :
    Set.InjOn (lineEdge x 1) (↑(Finset.range n)) := by
  intro i p j q h
  have d := congrArg (fun e : Plane.Edge N => e.1.2) h
  simp only [lineEdge,advance_y,add_right_inj] at d
  exact short_cast ((mem_range.mp p).trans a) ((mem_range.mp q).trans a) d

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
