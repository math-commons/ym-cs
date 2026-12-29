import StripCutWordBandEventL2WilsonDispSeparation
import StripCutWordBandEventL2WilsonDispCap
/-! A common point of two translated caps bounds their separation. The three-dimensional grid gives disjoint translates with explicit constants. -/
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

lemma two_squares (a b x : ℝ) : (a-b)^2 ≤ 2*((a-x)^2+(b-x)^2) := by
  linarith only [sq_nonneg (a+b-2*x)]

lemma triangle (A B X : SU) :
    dist2 A B ≤ 2*(dist2 A X + dist2 B X) := by
  simp only [dist2,← chord]
  linarith only [two_squares (w0 A) (w0 B) (w0 X),two_squares (w1 A) (w1 B) (w1 X),
    two_squares (w2 A) (w2 B) (w2 X),two_squares (w3 A) (w3 B) (w3 X)]

def patch (n : ℕ) (B : ℝ) (s : Cube m) :=
  (fun X => (point3 s)⁻¹ * X) ⁻¹' cap n B

lemma near_patch {B : ℝ} {X : SU} {s : Cube m} (e : X ∈ patch n B s) :
    (n:ℝ)*dist2 (point3 s) X ≤ 2*B := by
  change (n:ℝ)*(1-halfTrace ((point3 s)⁻¹*X)) ≤ B at e
  unfold dist2
  linarith only [e]

theorem packing {B : ℝ} (q : 32*B*(m:ℝ)^2 < n) :
    Pairwise (fun s t : Cube m => Disjoint (patch n B s) (patch n B t)) := by
  intro s t h
  apply Set.disjoint_left.mpr
  intro X a b
  have u : (n:ℝ)*dist2 (point3 s) (point3 t) ≤ 8*B := by
    linarith only [mul_le_mul_of_nonneg_left (triangle (point3 s) (point3 t) X)
      (Nat.cast_nonneg (α:=ℝ) n),near_patch a,near_patch b]
  linarith only [mul_le_mul_of_nonneg_left u (sq_nonneg (2*(m:ℝ))),
    mul_le_mul_of_nonneg_left (separated h) (Nat.cast_nonneg (α:=ℝ) n),q]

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
