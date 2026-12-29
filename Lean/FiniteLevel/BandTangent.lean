import BandSquare
import MeshChord
/-!
# Low moments force a lower bound, a distant moment an upper bound
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.ShortTrace ConvexMesh
namespace SingleCut

variable {Z w : ℕ → ℝ} {d k m n : ℕ} {a e B : ℝ}

theorem LocalBudget.lower (v : LocalBudget Z d a e) (h : Padded Z w)
    (p : 0 < k) :
    (d:ℝ) - k*(e + (16*a)^2) ≤ Z (2*k) := by
  have u := h.2.2 (2*k) (by positivity)
  have t := v.kept h
  calc
    _ ≤ (d:ℝ) + k * ((∑ i ∈ range d, w i^2) - d) := by
      linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) k)]
    _ = ∑ i ∈ range d, (1+(k:ℝ)*(w i^2-1)) := by
      rw [sum_add_distrib,← mul_sum,sum_sub_distrib]
      simp
    _ ≤ ∑ i ∈ range d, w i^(2*k) := by
      apply sum_le_sum
      intro i _
      have q := one_add_mul_le_pow (show -2 ≤ w i^2-1 by nlinarith only [sq_nonneg (w i)]) k
      rw [show 1+(w i^2-1) = w i^2 by ring,← pow_mul] at q
      exact q
    _ ≤ _ := (u.summable.sum_le_tsum _ (fun i _ => pow_nonneg (h.1 _) _)).trans_eq u.tsum_eq

lemma weight_le (h : Padded Z w) (p : 0 < n) (i : ℕ) : w i ^ n ≤ Z n :=
  le_hasSum (h.2.2 n p) i fun j _ => pow_nonneg (h.1 j) _

lemma moment_le (h : Padded Z w) (p : 0 < n) (q : 0 < k) :
    Z (n*k) ≤ Z n ^ k := by
  have z := sum_power (h.2.2 n p).summable (fun i => pow_nonneg (h.1 i) n) q
  simp only [← pow_mul,(h.2.2 n p).tsum_eq,(h.2.2 (n*k) (by positivity)).tsum_eq] at z
  exact z

theorem distant_upper (h : Padded Z w) (p : 0 < m) (q : 0 < n)
    (b : Z (n*m) ≤ B) :
    Z (n+2) ≤ (1+B/m)*Z 2 := by
  have g (i : ℕ) : w i ^ n ≤ 1+B/m := by
    have z : (w i^n)^m ≤ B := by rw [← pow_mul]; exact (weight_le h (by positivity) i).trans b
    have s := one_add_mul_le_pow (show -2 ≤ w i^n-1 by
      linarith only [pow_nonneg (h.1 i) n]) m
    rw [show 1+(w i^n-1) = w i^n by ring] at s
    exact sub_le_iff_le_add'.mp ((le_div_iff₀ (Nat.cast_pos.mpr p)).mpr (by linarith only [s,z]))
  apply hasSum_le _ (h.2.2 _ (by omega)) ((h.2.2 2 two_pos).mul_left _)
  intro i
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (g i) (sq_nonneg _)

end SingleCut

#print axioms SingleCut.LocalBudget.lower
#print axioms SingleCut.weight_le
#print axioms SingleCut.moment_le
#print axioms SingleCut.distant_upper

end FiveBox
end YMCS.Marked.FiniteLevel
