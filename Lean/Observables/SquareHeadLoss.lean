import OctaveBare
import SquareFraction
import BandPanel
import CutLimit

/-!
# The missed mass and the purity excess control every leading heat weight
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.SquareSequence
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
open Band
variable {l d : ℕ} {S : ℝ}
variable {B C D e b u v w : ℝ}
variable {Y A : ℕ → ℝ}

lemma head_error (X : ℕ → ℝ) (d : ℕ) (z : 0 ≤ S)
    (h : (1-δ)*S ≤ ∑ i ∈ range d, X i)
    (b : d * (∑ i ∈ range d, X i ^ 2) ≤ (1+δ)*S^2)
    (j : 3*d*δ ≤ ε^2) :
    ∑ i ∈ range d, ((d:ℝ)*X i-S)^2 ≤ (ε*S)^2 := by
  have r (i : ℕ) : ((d:ℝ)*X i-S)^2 = d*(d*X i^2) - 2*d*S*X i + S^2 := by ring
  simp only [r,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  have p := Nat.cast_nonneg (α:=ℝ) d
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(d:ℝ)*S by positivity),
    mul_le_mul_of_nonneg_left b p,mul_le_mul_of_nonneg_right j (sq_nonneg S)]

lemma weight_error (h : HeatList f X) (a : fraction X d 1 ≤ δ)
    (b : d * exp (f 2 - 2*f 1) ≤ 1+δ)
    (z : 0 ≤ ε) (j : 3*d*δ ≤ ε^2) {i : ℕ} (u : i < d) :
    |d*X i - exp (f 1)| ≤ ε * exp (f 1) := by
  rw [fraction_rest h one_pos,div_le_iff₀ (exp_pos _)] at a
  rw [exp_sub,two_mul,exp_add,← sq,← mul_div_assoc,div_le_iff₀ (by positivity)] at b
  have y := h.sides d one_pos
  have x := h.sides d (by norm_num : (0:ℝ)<2)
  simp only [rpow_one] at y
  simp only [Real.rpow_two] at x
  have r := head_error X d (exp_pos (f 1)).le
    (by linarith only [y,a] : (1-δ)*exp (f 1) ≤ _) (le_trans
      (mul_le_mul_of_nonneg_left (by linarith only [x, rest_nn h d 2])
        (Nat.cast_nonneg (α:=ℝ) d)) b) j
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  exact (single_le_sum (f:=fun t => ((d:ℝ)*X t-exp (f 1))^2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr u)).trans r

#print axioms head_error
#print axioms weight_error

end YMCS.Five.Exterior.Slab.SquareSequence
