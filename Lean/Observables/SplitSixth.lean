import BandTwoPhysical
import ReadNecessary

/-!
# A sixth moment estimate for changing the length of a box
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
variable {u J : ℝ}

lemma sixth_point (p : 0 ≤ x) (h : penalty x ≤ 9/1024) :
    x^6-2*x^4+x^2 ≤ 8/5 * penalty x := by
  have a : x ≤ 11/10 := by
    by_contra! l
    have y : (11/10)*(11/10-1)^2*(11/10+2) ≤ penalty x := by
      unfold penalty
      gcongr
    linarith only [h,y]
  have g : x*(x+1)^2 ≤ 8/5*(x+2) := by
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith : 0 ≤ x+1) (by linarith : x+1 ≤ 21/10) 2) p,a]
  unfold penalty
  linarith only [mul_le_mul_of_nonneg_right g (show 0 ≤ x*(x-1)^2 by positivity)]

lemma Quartic.sixth (v : Quartic W d u D) (w : HasSum (fun i => W i^6) L)
    (r : u ≤ 6*e) (q : D ≤ d+3*e) (s : e ≤ 1/1024) :
    (d:ℝ)-6*e ≤ D ∧ L-2*D+d ≤ 72/5*e := by
  have i := v.penalties
  have j : 0 ≤ ∑' n, penalty (W n) := tsum_nonneg (fun n => penalty_nn (v.nn n))
  rw [i.tsum_eq] at j
  refine ⟨by linarith only [r,j],?_⟩
  have h := (w.sub (v.fourth.mul_left 2)).add v.second
  have y : L-2*D+d ≤ 8/5*(u-((d:ℝ)-D)) := by
    apply hasSum_le _ h (i.mul_left (8/5))
    intro n
    have k := i.summable.le_tsum n (fun m _ => penalty_nn (v.nn m))
    rw [i.tsum_eq] at k
    exact sixth_point (v.nn n) (by linarith only [k,r,q,s])
  linarith only [y,r,q]

lemma sixth_ratio (a : 2 ≤ d) (h : d-6*e ≤ D) (w : L-2*D+d ≤ 72/5*e)
    (s : e ≤ 1/1024) (p : 0 ≤ e) (q : D^2*(1+x) = d*L) : x ≤ 9*e := by
  have i : (2:ℝ) ≤ d := by exact_mod_cast a
  have j : (99/100)*(d:ℝ) ≤ D := by linarith only [i,s,h]
  have k := pow_le_pow_left₀ (show 0 ≤ 99/100*(d:ℝ) by positivity) j 2
  apply le_of_mul_le_mul_left _ (show 0 < D^2 from pow_pos (by linarith : 0 < D) 2)
  linarith only [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg d),q,sq_nonneg (D-d),
    mul_le_mul_of_nonneg_right k p,
    mul_le_mul_of_nonneg_right i (show 0 ≤ (d:ℝ)*e by positivity),
    mul_nonneg (Nat.cast_nonneg d) p]

#print axioms sixth_point
#print axioms Quartic.sixth
#print axioms sixth_ratio

end YMCS.Five.Exterior.Slab.Band
