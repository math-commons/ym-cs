import MeshCauchy

namespace YMCS.MeshCauchy
open Complex Metric
variable {f : ℂ → ℂ} {M h s r : ℝ} {u : ℂ}

theorem iterate (hr : 0 < r) (hh : 0 < h) (lo : h ≤ r)
    (hm : 0 ≤ M) (hu : 0 < ‖u-1‖) (gap : 2*h ≤ r * ‖u-1‖)
    (hf : ∀ z : ℂ, ‖z‖ ≤ s → DifferentiableAt ℂ f z)
    (bound : ∀ z : ℂ, ‖z‖ ≤ s → ‖f z‖ ≤ M) (e : equivariant s h u f)
    (n : ℕ) (hn : n*(2*r) ≤ s) : ‖f 0‖ ≤ M / 2^n := by
  induction n generalizing f M s with
  | zero =>
    push_cast at hn
    simpa using bound 0 (by simpa using hn)
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn
    have small : h ≤ s := by linarith [mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ 2*r by positivity)]
    have z := same_value e hu 0 (by simpa)
    rw [Nat.cast_zero,zero_mul] at z
    have atMesh : equivariant (s-2*r) h u (difference h u f) := by
      intro k he
      have sk := same_value e hu (k+1) (by push_cast; linarith)
      rw [Nat.cast_succ,add_mul,one_mul] at sk
      rw [sk,same_value e hu k (by linarith),e k (by linarith)]
    have t := shrink hr hh lo hm hu gap hf bound
    have y := ih (M := M/2) (by positivity) (fun w hw => (t w hw).1)
      (fun w hw => (t w hw).2) atMesh (by linarith)
    rwa [z,div_div,← pow_succ'] at y

theorem decay (hs : 0 < s) (hm : 0 ≤ M) (hh : 0 < h)
    (hf : ∀ z : ℂ, ‖z‖ ≤ s → DifferentiableAt ℂ f z)
    (bound : ∀ z : ℂ, ‖z‖ ≤ s → ‖f z‖ ≤ M)
    {d : ℝ} (cycle : |h*d| ≤ Real.pi)
    (shift : equivariant s h (exp (I * ↑(h*d))) f) :
    Real.exp (|d| * s/(2*Real.pi)*Real.log 2) * ‖f 0‖ ≤ 2*M := by
  by_cases hd : d = 0
  · have u := bound 0 (by simp [hs.le])
    simp only [hd,abs_zero,zero_mul,zero_div,Real.exp_zero,one_mul]
    linarith
  have dp := abs_pos.mpr hd
  let r := Real.pi / |d|
  have rp : 0 < r := by unfold r; positivity
  let x := |d| * s/(2*Real.pi)
  have xp : 0 < x := by unfold x; positivity
  have prod : x*(2*r) = s := by unfold x r; field_simp
  have lo := ShiftDecay.chord cycle
  rw [abs_mul, abs_of_pos hh] at lo
  have hu := lt_of_lt_of_le (by positivity) lo
  have gap : 2 * h ≤ r * ‖exp (I*↑(h*d))-1‖ := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left lo rp.le)
    unfold r
    field_simp
  let n := ⌊x⌋₊
  have hn : (n : ℝ) * (2*r) ≤ s :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le xp.le) (show 0 ≤ 2*r by positivity)).trans_eq prod
  have le : h ≤ r := by
    rw [abs_mul,abs_of_pos hh] at cycle
    exact (le_div_iff₀ dp).mpr cycle
  have w := iterate rp hh le hm hu gap hf bound shift n hn
  have lim : Real.exp (x * Real.log 2) ≤ (2 : ℝ)^n * 2 := by
    have e := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one x).le
        (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))
    rw [add_mul,one_mul,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num)] at e
    exact e
  refine (mul_le_mul lim w (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp

end YMCS.MeshCauchy
