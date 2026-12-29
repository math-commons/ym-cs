import StripCutWordBandEventL2WilsonDispTwistBlockCriterion
/-! Many distinct rotations of squared distance of order one over the perimeter. -/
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

variable {L M : ℕ} {u B : ℝ} {μ : Measure SU} [IsProbabilityMeasure μ]

def grid (h : L ≤ m) (i : Fin L) : Cube m :=
  (Fin.castLE h i,Fin.castLE h i,Fin.castLE h i)

lemma grid_inj (h : L ≤ m) : Injective (grid h) := by
  intro i j e
  exact Fin.ext (congrArg (fun a : Cube m => a.1.val) e)

lemma grid_trace (h : L ≤ m) (i : Fin L) :
    halfTrace (point3 (grid h i)) =
      √(1-3*((i.val:ℝ)/(2*m))^2) := by
  rw [t0]
  let a := (i.val:ℝ)/(2*m)
  change √(1-a^2-a^2-a^2) = √(1-3*a^2)
  ring_nf

lemma grid_small (h : L ≤ m) (p : 2*L ≤ m) (i : Fin L) :
    point3 (grid h i) ∈ nearId ∧
      (m:ℝ)^2 * (1-halfTrace (point3 (grid h i))) ≤ (L:ℝ)^2 := by
  have e : 0 < m := lt_of_lt_of_le (Nat.zero_lt_of_lt i.isLt) h
  let a := (i.val:ℝ)/(2*m)
  have b : a ≤ 1/4 := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(m:ℝ))).mpr
    have y : 2*(i.val:ℝ) ≤ m := by exact_mod_cast (by omega : 2*i.val ≤ m)
    linarith
  have z : 0 ≤ a := by unfold a; positivity
  have t := pow_le_pow_left₀ z b 2
  have f : 0 ≤ 1-3*a^2 := by linarith
  have c := Real.sq_sqrt f
  have j : 1/2 < √(1-3*a^2) := by nlinarith [Real.sqrt_nonneg (1-3*a^2)]
  have r : 1-√(1-3*a^2) ≤ 3*a^2 := by nlinarith [Real.sqrt_nonneg (1-3*a^2)]
  change 1/2 < halfTrace _ ∧ _
  rw [grid_trace]
  refine ⟨j,(mul_le_mul_of_nonneg_left r (sq_nonneg (m:ℝ))).trans ?_⟩
  have l : (i.val:ℝ) ≤ L := by exact_mod_cast i.isLt.le
  rw [show (m:ℝ)^2 * (3*a^2) = 3*(i.val:ℝ)^2/4 by unfold a; field_simp; ring]
  linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) l 2,sq_nonneg (i.val:ℝ)]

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
