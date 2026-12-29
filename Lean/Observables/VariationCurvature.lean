import VariationPowers

/-!
# The first three power sums bound every longer heat trace up to a quadratic loss
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Variation
open Torus Torus.ShortTrace
open LimitRank
variable {r m n j d : ℕ} {A B D E z x y u t s L ε δ μ : ℝ}
variable {W : ℕ → ℝ} {F : Box} {S : Spectrum F}

lemma safe_mode (h : Three W A B D) (c : D - 2*B + A ≤ 4*ε)
    (v : 16*(m:ℝ)^2*ε ≤ 1) (i : ℕ) : m*(W i-1) ≤ 1/2 := by
  have t : W i*(W i-1)^2 ≤ D-2*B+A := h.defect.tsum_eq ▸
    h.defect.summable.le_tsum i (fun j _ => mul_nonneg (h.nn j) (sq_nonneg _))
  by_cases p : W i ≤ 1
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (sub_nonpos.mpr p)).trans
      (by norm_num)
  have y : (W i-1)^2 ≤ 4*ε :=
    (le_mul_of_one_le_left (sq_nonneg _) (le_of_not_ge p)).trans (t.trans c)
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left y (sq_nonneg (m:ℝ)),v]

lemma trace_change (h : Three W A B D)
    (u : HasSum (fun i => W i ^ (m+1)) E) (c : D - 2*B + A ≤ 4*ε)
    (v : 16*(m:ℝ)^2*ε ≤ 1) :
    |E - (A + m*(B-A))| ≤ (m:ℝ)^2*(D-2*B+A) := by
  have j := u.sub (h.first.add ((h.second.sub h.first).mul_left (m:ℝ)))
  have k := h.defect.mul_left ((m:ℝ)^2)
  have b (i) :
      |W i^(m+1) - (W i + m*(W i^2-W i))| ≤ (m:ℝ)^2*(W i*(W i-1)^2) := by
    rw [show W i^(m+1) - (W i + m*(W i^2-W i)) =
      W i * (W i^m - (1+m*(W i-1))) by ring,abs_mul,abs_of_nonneg (h.nn _),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (curvature (h.nn _) (safe_mode h c v i)) (h.nn _)
  exact abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (b i)).1) k.neg j,
    hasSum_le (fun i => (abs_le.mp (b i)).2) j k⟩

theorem trace_control (h : Three W A B D) (u : HasSum (fun i => W i ^ n) E)
    (a : |A-x| ≤ ε) (b : |B-x| ≤ ε) (c : |D-x| ≤ ε)
    (p : 0 < n) (v : 16*(n:ℝ)^2*ε ≤ 1) :
    |E-x| ≤ 8*(n:ℝ)^2*ε := by
  have e := (abs_nonneg _).trans a
  obtain _|m := n
  · omega
  push_cast at v ⊢
  have w : 16*(m:ℝ)^2*ε ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α:=ℝ) m]) e) v
  rw [abs_le] at a b c ⊢
  have f : D-2*B+A ≤ 4*ε := by linarith
  have g := abs_le.mp (trace_change h u f w)
  have j := mul_le_mul_of_nonneg_left f (sq_nonneg (m:ℝ))
  have q := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) e
  have r := mul_nonneg (sq_nonneg (m:ℝ)) e
  constructor
  · linarith only [e,q,r,a,g,j,mul_le_mul_of_nonneg_left
      (show -2*ε ≤ B-A by linarith) (Nat.cast_nonneg (α:=ℝ) m)]
  linarith only [e,q,r,a,g,j,mul_le_mul_of_nonneg_left
    (show B-A ≤ 2*ε by linarith) (Nat.cast_nonneg (α:=ℝ) m)]

#print axioms safe_mode
#print axioms trace_change
#print axioms trace_control

end YMCS.Five.Exterior.Variation
