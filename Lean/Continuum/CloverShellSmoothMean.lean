import CloverShellSmoothBand
/-! Summing the geometric tail recovers the full signed clover, including very high levels. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {w l h : ℕ} {ρ X Y : ℝ}

lemma variation_range (f : ℕ → ℕ → ℂ) (n d h s : ℕ) :
    variation d (fun s => ∑ j ∈ range n, f j s) h s =
      ∑ j ∈ range n, variation d (f j) h s := by
  induction h generalizing s with
  | zero => rfl
  | succ h ih => simp only [variation,ih,sum_sub_distrib]

lemma high_partial (g : 0 ≤ β) (t : 0 < i) (q : stripCap β l i m b B)
    (e : 8+(2*i+2*i*h) ≤ s) (p : Label) (n d : ℕ) :
    ((2*i:ℕ):ℝ)^h * ‖variation d (fun s =>
      partialMean β l (dim s m b) p n * pay β l m b (2*i) s) h s‖ ≤
      amplitude B*(d:ℝ)^h := by
  simp only [partialMean,sum_mul]
  rw [variation_range (fun j s => bandMean β l (dim s m b) p j * pay β l m b (2*i) s)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ ((2*i:ℕ):ℝ)^h)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun j _ => high_band g t q e p j d).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simpa only [Nat.zero_add,pow_zero,mul_one] using tail_series B 0 n

def meanAt (β : ℝ) (k : ℤ) (m b : ℕ) (p : Label) (s : ℕ) :=
  target β k p (0 : Site (dim s m b))

theorem high_mean (g : 0 ≤ β) (t : 0 < i) (q : stripCap β l i m b B)
    (e : 8+(2*i+2*i*h) ≤ s) (a : 7 ≤ m) (c : 7 ≤ b) (p : Label) (d : ℕ) :
    ((2*i:ℕ):ℝ)^h * ‖variation d (fun s =>
      meanAt β l m b p s * pay β l m b (2*i) s) h s‖ ≤ amplitude B*(d:ℝ)^h := by
  refine le_trans (le_of_eq ?_) (high_partial g t q e p ⌈β⌉₊ d)
  refine congrArg (fun x : ℂ => ((2*i:ℕ):ℝ)^h * ‖x‖) (variation_local d h s ?_)
  intro n hn
  have w : Wide (dim n m b) := by
    intro z
    fin_cases z <;> simp [dim,Torus.Bridge.Chart.length] <;> omega
  rw [meanAt,exact_mean w g]

end Unpaired

end YMCS.Marked.Shell
end
