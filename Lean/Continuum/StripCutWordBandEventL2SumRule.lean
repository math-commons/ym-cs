import StripCutWordBandEventL2Circle
/-! Weighted second differences telescope exactly. On a decreasing convex segment they spend at most the net drop. -/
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

def curvatureAt (F : ℕ → ℝ) (j : ℕ) := F j + F (j+2) - 2*F (j+1)

theorem summation (F : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, ((j:ℝ)+1)*curvatureAt F j) =
      F 0 - F n - n*(F n - F (n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,curvatureAt]
    push_cast
    ring

lemma sparse (F : ℕ → ℝ) (P : ℕ → ℝ) (n : ℕ)
    (a : ∀ j < 4*n, 0 ≤ curvatureAt F j)
    (b : F (4*n+1) ≤ F (4*n))
    (h : ∀ r < n, P r ≤ curvatureAt F (4*r)) :
    (∑ r ∈ Finset.range n, (4*(r:ℝ)+1)*P r) ≤ F 0 - F (4*n) := by
  let D := fun j : ℕ => ((j:ℝ)+1)*curvatureAt F j
  have q : (Finset.range n).image (fun r => 4*r) ⊆ Finset.range (4*n) := by
    intro j x
    obtain ⟨r,y,rfl⟩ := mem_image.mp x
    exact mem_range.mpr (by have := mem_range.mp y; omega)
  calc
    _ ≤ ∑ r ∈ Finset.range n, D (4*r) := by
      refine sum_le_sum fun r y => ?_
      simp only [D,Nat.cast_mul,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (h r (mem_range.mp y)) (by positivity)
    _ = ∑ j ∈ (Finset.range n).image (fun r => 4*r), D j :=
      (sum_image (by intro i _ j _ e; omega)).symm
    _ ≤ ∑ j ∈ Finset.range (4*n), D j := sum_le_sum_of_subset_of_nonneg q
      (fun j y _ => mul_nonneg (by positivity) (a j (mem_range.mp y)))
    _ ≤ _ := (summation F (4*n)).le.trans
      (sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr b)))

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
