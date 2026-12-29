import LoopMarkedCalibrate

/-!
# A sum of one-site Gaussian envelopes dominates all terms visible at an occurrence
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

open YMCS.Curvature.Jet
variable {α ι E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input ι α E ℂ) (P : Parameters)
    (m : α →₀ ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)

variable (n : ℕ) (d : α → ℝ) (hd : ∀ a, 0 < d a) (bd : ∀ a, ‖V.coeff a‖ ≤ d a)
    (hn : 0 < n)

def beacon (P : Parameters) (x : E) :=
  Input.Q P x ^ 6 * Real.exp (Input.Q P x ^ 2/4)

def cover (X : ι → E) := ((n:ℝ)/parcel n) * ∑ i ∈ used V m, beacon P (X i)

omit [MeasurableSpace E] in
lemma beacon_nn (x : E) : 0 ≤ beacon P x := mul_nonneg (by positivity) (Real.exp_pos _).le

lemma covers_point (X : ι → E) {i : ι} (hi : i ∈ used V m) :
    Real.exp (Input.Q P (X i)^2/4) ≤ ∑ j ∈ used V m, beacon P (X j) := by
  refine le_trans ?_ (single_le_sum (f:=fun j => beacon P (X j)) (fun _ _ => beacon_nn P _) hi)
  exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ (le_max_left _ _))

variable [LinearOrder ι] [Fintype ι] (row : Row V P)
include hn hd bd row
theorem covers_cost (h : highOrder V m = n) (B : Finset ι) (X : ι → E) :
    (∑ j ∈ range n, bucket m (prices V P n d) (raw V P B X) ^ (j+1)) ≤
      cover V P m n X := by
  have u := used_present V m (h.symm ▸ hn)
  obtain ⟨i,hi,g⟩ := Finset.exists_max_image (used V m) (fun i => Input.Q P (X i)) u
  have b := sum_letters V P m n d hd bd hn row h B X (le_max_left _ _) g
  let M := ∑ j ∈ used V m, beacon P (X j)
  have y (j : ℕ) (hj : j ∈ range n) :
      bucket m (prices V P n d) (raw V P B X) ^ (j+1) ≤ M / parcel n := by
    refine (pow_le_pow_left₀ (bucket_pos m _ (fun i => (prices_pos V P n d hd hn i).le) _) b
      (j+1)).trans ?_
    refine (raised hn (Nat.succ_pos _) (mem_range.mp hj) _).trans ?_
    exact div_le_div_of_nonneg_right (covers_point V P m X hi)
      (zero_le_one.trans (parcel_one hn))
  refine (sum_le_sum y).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,cover]
  unfold M
  ring

#print axioms covers_point
#print axioms covers_cost
end YMCS.Torus.WilsonLoop.Marked.High
