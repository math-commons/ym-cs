import StripCutCriterion
/-! Identical masks give a nonnegative cyclic correlation. At fixed circumference the discrete second difference is a sum of squares of energy-weight differences. -/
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
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

variable {g β : ℝ} {k : ℤ} {A B : ℕ} {α w : ℕ → ℝ} {G : Period → ℝ}

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {N : Shape} {I J : Type} [Fintype I] [Fintype J]

lemma reflected_nonneg (H : Panel) (P : WilsonSlice.Mat H.J) (m n : ℕ) :
    0 ≤ (reflected H P m n).re := by
  rw [expand_trace,Complex.ofReal_re]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (pow_nonneg ((basis H).nn _) _) (pow_nonneg ((basis H).nn _) _))
      (sq_nonneg _)

theorem reflected_curvature (H : Panel) (P : WilsonSlice.Mat H.J) (m n : ℕ) :
    (reflected H P (m+2) n).re + (reflected H P m (n+2)).re -
      2*(reflected H P (m+1) (n+1)).re =
      ∑ i, ∑ j, (basis H).e i ^ m * (basis H).e j ^ n *
        ((basis H).e i - (basis H).e j)^2 * ‖rotate H P j i‖^2 := by
  simp only [expand_trace,Complex.ofReal_re,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [pow_add]
  ring

lemma finite_positive (p : 0 ≤ β) (e : Inserts H β k A B j)
    (u : SliceTest A B) (m n : ℕ) : 0 ≤ finiteValue β k j u m n := by
  obtain ⟨P,_,_,r⟩ := e u
  rw [finiteValue,← r]
  exact div_nonneg (reflected_nonneg H P _ _) (signed_pos p _ _ _).le

lemma finite_curvature (p : 0 ≤ β) (e : Inserts H β k A B j)
    (u : SliceTest A B) (m n : ℕ) :
    2*finiteValue β k j u (m+1) (n+1) ≤
      finiteValue β k j u (m+2) n + finiteValue β k j u m (n+2) := by
  obtain ⟨P,_,_,r⟩ := e u
  have a : height2 (m+2+1) (n+1) = height2 (m+1+1) (n+1+1) := by unfold height2; omega
  have b : height2 (m+1) (n+2+1) = height2 (m+1+1) (n+1+1) := by unfold height2; omega
  simp only [finiteValue,← r,a,b]
  rw [← add_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (signed_pos p _ _ _).le
  apply sub_nonneg.mp
  rw [reflected_curvature H P (m+1) (n+1)]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg ((basis H).nn _) _)
      (pow_nonneg ((basis H).nn _) _)) (sq_nonneg _)) (sq_nonneg _)

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
