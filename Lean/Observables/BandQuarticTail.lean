import BandQuartic

/-!
# A quadratic estimate for excess effective count at double time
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
variable {u : ℝ}

lemma Quartic.tail_sq (v : Quartic W d u D) :
    d - D ≤ 2 * ∑' i, W (i+d)^2 := by
  have o := v.second.summable.sum_add_tsum_nat_add d
  rw [v.second.tsum_eq] at o
  have m : (∑ i ∈ range d, (2*W i^2 - 1)) ≤ ∑ i ∈ range d, W i^4 :=
    sum_le_sum fun i _ => by nlinarith only [sq_nonneg (W i^2-1)]
  rw [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one] at m
  have a := v.fourth.summable.sum_le_tsum (range d) (fun i _ => pow_nonneg (v.nn i) 4)
  rw [v.fourth.tsum_eq] at a
  linarith only [o,m,a]

lemma Quartic.tail_lt (v : Quartic W d u D) (i : ℕ)
    (q : u - ((d:ℝ)-D) < (2-3*b)*b) (j : b ≤ 1/6) (h : D ≤ d) (w : u ≤ 1/2) :
    W (i+d) ≤ b := by
  by_contra! f
  have y := v.penalties.summable.le_tsum (i+d) (fun k _ => penalty_nn (v.nn k))
  rw [v.penalties.tsum_eq] at y
  exact q.not_ge ((penalty_mid j f.le (v.small w h i)).trans y)

theorem Quartic.deficit (v : Quartic W d u D)
    (z : 0 ≤ b) (j : b ≤ 1/6) (m : u ≤ 2*b-b^2) : d - D ≤ 2*b^2 := by
  by_contra! f
  have q : u - ((d:ℝ)-D) < (2-3*b)*b := by linarith only [m,f]
  have h : D ≤ d := by nlinarith only [f]
  have w : u ≤ 1/2 := by nlinarith only [m,j]
  have p : 0 < 2-3*b := by linarith only [j]
  have r (i : ℕ) : (2-3*b)*W (i+d) ≤ penalty (W (i+d)) :=
    penalty_small (v.nn _) (v.tail_lt i q j h w)
  have a := (summable_nat_add_iff d).mpr v.first.summable
  have l := (summable_nat_add_iff d).mpr v.penalties.summable
  have k : ∑' i, W (i+d) ≤ b := by
    apply le_of_mul_le_mul_left _ p
    rw [← tsum_mul_left]
    refine ((a.mul_left _).tsum_le_tsum r l).trans ?_
    have b' := v.penalties.summable.sum_add_tsum_nat_add d
    rw [v.penalties.tsum_eq] at b'
    linarith only [q,b',sum_nonneg (s:=range d) (fun i _ => penalty_nn (v.nn i))]
  have y := (summable_nat_add_iff d).mpr v.second.summable
  have t : ∑' i, W (i+d)^2 ≤ b*b := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right k z)
    rw [← tsum_mul_right]
    refine y.tsum_le_tsum ?_ (a.mul_right _)
    intro i
    rw [sq]
    exact mul_le_mul_of_nonneg_left (v.tail_lt i q j h w) (v.nn _)
  linarith only [f,v.tail_sq,t]

#print axioms Quartic.tail_sq
#print axioms Quartic.tail_lt
#print axioms Quartic.deficit

end YMCS.Five.Exterior.Slab.Band
