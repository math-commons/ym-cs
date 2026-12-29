import PlateauSpectrum
/-!
# High differences on an enlarged axis from trace flatness and a small tail
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
structure Band (f : ℝ → ℝ) (d B ε : ℝ) (K : ℕ) : Prop where
  flat : Flat f d B ε
  heat : ∃ X, HeatList f X ∧ Tail X (ε^K)

lemma high_small (p : 0 ≤ x) (e : x < 1/2) (q : 0 < h) (a : 1 ≤ t) (k : ℕ) :
    high t h k x ≤ small x := by
  rw [small,if_pos e,high]
  have v : x ≤ 1 := by linarith
  have u := Real.rpow_le_rpow_of_exponent_ge_of_imp p v a (by intro _ g; linarith)
  rw [rpow_one] at u
  have b : (x ^ h - 1)^2 ≤ 1 := by
    nlinarith [Real.rpow_nonneg p h,Real.rpow_le_one p v q.le]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) b)).trans u

lemma high_large (k : ℕ) (p : 0 ≤ x) (a : x^t ≤ 32*x) (e : (x^h-1)^2 ≤ 8*δ) :
    high t h (k+1) x ≤ (32*(8*δ)^k)*spread h x := by
  rw [high,pow_succ,spread]
  have q := mul_le_mul a (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sq_nonneg _) e k) (sq_nonneg (x^h-1))) (by positivity) (by positivity)
  exact q.trans_eq (by ring)

lemma Flat.high_cap (a : Flat f d B δ) (w : HeatList f X) (l : 3 ≤ B)
    (e : 0 ≤ δ) (v : δ ≤ 1/128) (m : 1 ≤ t) (u : t ≤ 2*B)
    (p : 0 < h) (q : 1+2*h ≤ B) (k i : ℕ) :
    high t h (k+1) (X i) ≤ small (X i) + (32*(8*δ)^k)*spread h (X i) := by
  have b := w.1 i
  rcases lt_or_ge (X i) (1/2) with c|c
  · exact (high_small b c p m _).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (spread_nn h b)))
  exact (high_large k b (a.envelope w l v m u i) (a.cluster w p q c)).trans
    (le_add_of_nonneg_left (small_nn b))

lemma arithmetic (a : 0 ≤ δ) (k : ℕ) :
    δ^(k+1) + (32*(8*δ)^k)*(4*δ) ≤ (256*δ)^(k+1) := by
  rw [mul_pow,mul_pow]
  have b : (1:ℝ) + 128*8^k ≤ 256^(k+1) := by
    have r := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8) (n:=k)
    rw [pow_succ]
    linarith only [r,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) (by norm_num : (8:ℝ) ≤ 256) k]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b (pow_nonneg a (k+1)))
  exact le_of_eq (by ring)

#print axioms high_small
#print axioms high_large
#print axioms Flat.high_cap
#print axioms arithmetic
end YMCS.Marked.FiniteLevel.Plateau
