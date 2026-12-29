import MicroTaylor
/-!
# Recovering one Taylor coefficient from a small sample and the lower powers
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb
namespace Micro
variable {z : ℂ} {f : ℂ → ℂ} {R t : ℝ}

def headCost (f : ℂ → ℂ) (R : ℝ) (m : ℕ) :=
  ∑ i ∈ range m, ‖coef f R i‖

lemma prefix_le (f : ℂ → ℂ) (R : ℝ) (m : ℕ) (a : ‖z‖ ≤ 1) :
    ‖∑ i ∈ range m, coef f R i * z^i‖ ≤ headCost f R m := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) a)

theorem Disk.coefficient (h : Disk f R) (e : ‖z‖ = t) (a : t ≤ 1/2) (m : ℕ) :
    ‖coef f R m‖ * t^m ≤ ‖f ((R:ℂ)*z)‖ + headCost f R m + 4*t*t^m := by
  have v : 0 ≤ t := e ▸ norm_nonneg z
  have b : t < 1 := by linarith
  have l := h.tail e.le b (m+1)
  have r : 2 * t^(m+1) * (1-t)⁻¹ ≤ 4*t*t^m := by
    rw [← div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < 1-t),pow_succ]
    have g := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1-t by linarith)
      (show 0 ≤ 4*t*t^m by positivity)
    linarith only [g]
  rw [sum_range_succ,← sub_sub] at l
  have u := prefix_le f R m (e.le.trans b.le)
  have y := (norm_sub_le (f ((R:ℂ)*z)) _).trans (add_le_add le_rfl u)
  have g := (norm_sub_norm_le (coef f R m * z^m) _).trans
    ((norm_sub_rev _ _).le.trans (l.trans r))
  rw [norm_mul,norm_pow,e] at g
  linarith only [g,y]

#print axioms prefix_le
#print axioms Disk.coefficient

end Micro

end YMCS.Marked.FiniteLevel.Flow
