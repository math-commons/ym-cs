import StripCutWordBandEventL2WilsonDispChart
/-! Two distinct grid points differ by at least one grid spacing in one of the three real coordinates. -/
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

lemma level_exact (i : Fin m) : 2*(m:ℝ) * level i = i.val :=
  mul_div_cancel₀ _ (den i).ne'

lemma level_gap {i j : Fin m} (h : i ≠ j) :
    1 ≤ (2*(m:ℝ))^2 * (level i - level j)^2 := by
  rw [← mul_pow,mul_sub,level_exact,level_exact]
  have e : i.val ≠ j.val := fun u => h (Fin.ext u)
  rcases lt_or_gt_of_ne e with u|u
  · have p : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt u
    nlinarith only [p]
  · have p : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt u
    nlinarith only [p]

def dist2 (A B : SU) := 2*(1-halfTrace (A⁻¹*B))

lemma coord1 (A B : SU) : (w1 A-w1 B)^2 ≤ dist2 A B := by
  rw [dist2,← chord]
  linarith only [sq_nonneg (w0 A-w0 B),sq_nonneg (w2 A-w2 B),sq_nonneg (w3 A-w3 B)]

lemma coord2 (A B : SU) : (w2 A-w2 B)^2 ≤ dist2 A B := by
  rw [dist2,← chord]
  linarith only [sq_nonneg (w0 A-w0 B),sq_nonneg (w1 A-w1 B),sq_nonneg (w3 A-w3 B)]

lemma coord3 (A B : SU) : (w3 A-w3 B)^2 ≤ dist2 A B := by
  rw [dist2,← chord]
  linarith only [sq_nonneg (w0 A-w0 B),sq_nonneg (w1 A-w1 B),sq_nonneg (w2 A-w2 B)]

theorem separated {s t : Cube m} (h : s ≠ t) :
    1 ≤ (2*(m:ℝ))^2 * dist2 (point3 s) (point3 t) := by
  by_cases i : s.1 = t.1
  · by_cases j : s.2.1 = t.2.1
    · have k : s.2.2 ≠ t.2.2 := fun l => h (Prod.ext i (Prod.ext j l))
      exact (level_gap k).trans (mul_le_mul_of_nonneg_left
        (coord3 (point3 s) (point3 t)) (sq_nonneg _))
    exact (level_gap j).trans (mul_le_mul_of_nonneg_left
      (coord2 (point3 s) (point3 t)) (sq_nonneg _))
  exact (level_gap i).trans (mul_le_mul_of_nonneg_left
    (coord1 (point3 s) (point3 t)) (sq_nonneg _))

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
