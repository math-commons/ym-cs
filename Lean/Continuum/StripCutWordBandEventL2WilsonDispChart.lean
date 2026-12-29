import StripCutWordBandEventL2WilsonDispChord
/-! A real three-dimensional packing chart inside SU(2), with exact recovery of all grid indices from matrix coordinates. -/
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

abbrev Cube (m : ℕ) := Fin m × Fin m × Fin m

def level (i : Fin m) : ℝ := (i.val:ℝ)/(2*m)

lemma den (i : Fin m) : 0 < 2*(m:ℝ) := by
  have h : 0 < m := Nat.zero_lt_of_lt i.isLt
  positivity

lemma level_sq (i : Fin m) : level i ^ 2 ≤ 1/4 := by
  have e : (i.val:ℝ) < (m:ℝ) := by exact_mod_cast i.isLt
  have p : level i ≤ 1/2 := (div_le_iff₀ (den i)).mpr (by linarith)
  have z : 0 ≤ level i := by unfold level; positivity
  nlinarith only [p,z]

def point3 (s : Cube m) : SU :=
  let a := level s.1
  let b := level s.2.1
  let c := level s.2.2
  let z : ℂ × ℂ := (⟨Real.sqrt (1-a^2-b^2-c^2),a⟩,⟨b,c⟩)
  ⟨pairQ z, unit_pair z (by
    have u : 0 ≤ 1-a^2-b^2-c^2 := by
      dsimp only [a,b,c]
      linarith only [level_sq s.1,level_sq s.2.1,level_sq s.2.2]
    change Real.sqrt (1-a^2-b^2-c^2) * Real.sqrt (1-a^2-b^2-c^2) + a*a +
      (b*b+c*c) = 1
    rw [← sq,Real.sq_sqrt u]
    ring)⟩

lemma chart1 (s : Cube m) : w1 (point3 s) = level s.1 := rfl
lemma chart2 (s : Cube m) : w2 (point3 s) = level s.2.1 := rfl
lemma chart3 (s : Cube m) : w3 (point3 s) = level s.2.2 := rfl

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
