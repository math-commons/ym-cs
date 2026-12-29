import DepthWindow

/-! Exact geometric amplification on a tested interval. -/
set_option autoImplicit false
namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Ward Ward.Path Ward.Link Torus Torus.Cells OutputRow
open scoped Classical
noncomputable section

variable {M : ℕ → Shape} {P S : ∀ i, Map (M i) (M (i+1))}
    {s ε A ρ : ℝ} {hs : 0 < s} {N n m : ℕ}
    {x : ∀ i, Family (M i)}
    {K₀ L K C d : ℝ} {h : ℕ} {D E η : ℝ}


def geoCost (A : ℝ) (n : ℕ) := ∑ i ∈ range n, A^i

lemma geo_next (A : ℝ) (n : ℕ) : geoCost A (n+1) = geoCost A n * A + 1 := by
  rw [geoCost,geoCost,sum_range_succ',sum_mul,pow_zero]
  simp only [pow_succ]

lemma geo_nonneg (a : 0 ≤ A) (n : ℕ) : 0 ≤ geoCost A n :=
  sum_nonneg fun _ _ => by positivity

lemma geo_half (a : 0 ≤ A) (n : ℕ) : geoCost A n ≤ exposure A n / 2 := by
  induction n with
  | zero => norm_num [geoCost,exposure]
  | succ n ih =>
    have g := mul_le_mul_of_nonneg_right ih a
    have z := exposure_one a n
    rw [geo_next,exposure,pow_succ]
    unfold exposure at z g
    linarith

lemma geo_weaken (a : 0 ≤ A) (u : n ≤ h) : geoCost A n ≤ exposure A h / 2 :=
  (geo_half a n).trans (by
    unfold exposure
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by linarith) u) (by norm_num))

theorem exact_window (ha : 0 ≤ A) (c : ∀ i < N, CloseMaps hs A ε (P i) (S i))
    (ne : 0 ≤ E) (lo : ℕ)
    (e : ∀ i, lo ≤ i → i < n → fits hs (x (i+1) - (P i).run (x i)) E)
    (center : ∀ j, trim (x n j) = x n j)
    (hn : n ≤ N) (start : lo ≤ m) (h : m ≤ n) (y : Family (M m))
    (nd : 0 ≤ D) (old : fits hs (x m - y) D) :
    fits hs (x n - (pieceMap P m n h).run y) (A^(n-m)*D + geoCost A (n-m)*E) := by
  induction h using Nat.decreasingInduction generalizing D with
  | self =>
    simp only [pieceMap,trivial_interval,Nat.sub_self,pow_zero,one_mul,geoCost,range_zero,
      sum_empty,zero_mul,add_zero]
    intro j
    rw [Pi.sub_apply,same_arrow,← center j,← map_sub]
    exact (no_loss _ _).trans (old j)
  | of_succ m h ih =>
    have one := (c m (h.trans_le hn)).map (x m - y) D nd old
    rw [map_sub] at one
    have g := fits_plus (e m start h) one
    rw [sub_add_sub_cancel] at g
    have k := ih (by omega) ((P m).run y) (by positivity) g
    rw [pieceMap,longer _ h,← Arrow.sequential]
    refine fits_weaken k ?_
    rw [show n - m = n - (m+1) + 1 by omega,pow_succ]
    unfold geoCost
    rw [sum_range_succ]
    exact le_of_eq (by ring)

lemma Window.residual (u : Window s A ε K₀ L K C d h) (a : n ≤ h) :
    geoCost A n * (A*ε*K + (L+1)) ≤ K/4 := by
  have b := u.propagation
  have c := u.drift
  have g := u.fresh
  have z := u.initial.trans u.start
  refine (mul_le_mul_of_nonneg_right (geo_weaken b a) (by positivity :
    0 ≤ A*ε*K + (L+1))).trans ?_
  have q := mul_le_mul_of_nonneg_left u.initial (zero_le_one.trans (exposure_one b h))
  linarith only [q,u.budget,mul_le_mul_of_nonneg_right u.small z]

end
end YMCS.AnalyticHistory
