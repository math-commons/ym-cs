import TwinDissipate
/-!
# Accumulate short rotations at a quadratic cost
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step

variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Marked.FiniteLevel.Depth
variable {j m : ℕ} {S : ℝ}

open Prediction


lemma endpoint (n : ℕ) (f : ℕ → ℂ) :
    ‖f n - f 0‖^2 ≤ (n:ℝ)*∑ i ∈ range n, ‖f (i+1) - f i‖^2 := by
  have a := norm_sum_le (range n) (fun i => f (i+1)-f i)
  rw [Finset.sum_range_sub] at a
  refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans ?_
  simpa only [card_range] using sq_sum_le_card_mul_sum_sq (s:=range n)
    (f:=fun i => ‖f (i+1)-f i‖)

theorem walk (n m : ℕ) (T : Field M → Field N) (I : Laws M)
    (G : Field N) {D : ℝ} (u : ∀ H, difference m T I (H*G) H ≤ D) :
    difference m T I (G^n) 1 ≤ (n:ℝ)^2 * D := by
  have r (b : Tag N m) := endpoint n fun j => response T I b (G^j)
  simp only [pow_zero,pow_succ] at r
  refine (sum_le_sum (s:=univ) fun b _ => r b).trans ?_
  rw [← mul_sum,sum_comm]
  change (n:ℝ) * ∑ i ∈ range n, difference m T I (G^i * G) (G^i) ≤ _
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum (s:=range n)
    (fun i _ => u (G^i))

def penalty (M : Shape) (β : ℝ) (n : ℕ) := (n:ℝ)^2 * exp (charge M β n)

#print axioms walk

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
