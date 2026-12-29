import OctaveDrift

/-!
# A bounded sequence trapped between two expansion rates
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

lemma upper_trap (h : ∀ m, X m ≤ B)
    (u : ∀ m, n ≤ m → 2*X m - e ≤ X (m+1)) : X n ≤ e := by
  have v (k : ℕ) : X n-e ≤ (1/2)^k*(X (n+k)-e) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Nat.add_succ]
      linarith only [ih,mul_le_mul_of_nonneg_left (u (n+k) (by omega))
        (by positivity : (0:ℝ) ≤ (1/2)^k)]
  have w := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (B-e)
  rw [zero_mul] at w
  exact sub_nonpos.mp (ge_of_tendsto w (Eventually.of_forall fun k => (v k).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (h _) _) (by positivity))))

lemma lower_trap (u : ∀ m, n ≤ m → 3/4 * X m - e ≤ X (m+1)) (p : 0 < ε) :
    ∀ᶠ m in atTop, -ε-4*e < X m := by
  have v (k : ℕ) : (3/4)^k*(X n+4*e) ≤ X (n+k)+4*e := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,Nat.add_succ]
      linarith only [ih,u (n+k) (by omega)]
  have w := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_const (X n+4*e)
  rw [zero_mul] at w
  obtain ⟨k,h⟩ := eventually_atTop.mp (w.eventually (lt_mem_nhds (neg_neg_of_pos p)))
  filter_upwards [eventually_ge_atTop (n+k)] with m j
  have b := lt_of_lt_of_le (h (m-n) (by omega)) (v _)
  rw [show n+(m-n)=m by omega] at b
  linarith only [b]

theorem trap (h : ∀ m, X m ≤ B)
    (u : ∀ e : ℝ, 0 < e → ∀ᶠ m in atTop,
      3/4*X m-24*e ≤ X (m+1) ∧ 2*X m-24*e ≤ X (m+1)) :
    Tendsto X atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  obtain ⟨N,a⟩ := eventually_atTop.mp (u (ε/256) (by positivity))
  have l := lower_trap (n:=N) (fun m i => (a m i).1) (half_pos p)
  filter_upwards [l,eventually_ge_atTop N] with n j k
  have w := upper_trap h (n:=n) fun m i => (a m (k.trans i)).2
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith only [w,j,p]

#print axioms upper_trap
#print axioms lower_trap
#print axioms trap

end YMCS.Five.Exterior.Slab.SquareSequence
