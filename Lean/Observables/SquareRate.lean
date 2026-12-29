import SquareIteration

/-!
# Scale-dependent square iteration with a prescribed physical rate
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}

/-- All lengths in this test, including the rate, use the original physical units. -/
structure SquareAt (F : Box) (R α : ℝ) : Prop where
  length : 0 < R
  rate : 0 < α
  small : defect F R ≤ 1/14
  start : defect F R ≤ 32/441 * exp (-α*R)

theorem SquareAt.next (a : Trace F) (v : SquareAt F R α) : SquareAt F (2*R) α := by
  have i := v.length
  have h := square_cool a i v.small
  have d := nonneg a i (by positivity : 0 < 2*R) (by positivity : 0 < 2*R)
  refine ⟨by positivity,v.rate,h.trans ?_,h.trans ?_⟩
  · unfold defect
    linarith only [pow_le_pow_left₀ d v.small 2]
  rw [show -α*(2*R) = -α*R + -α*R by ring,exp_add]
  unfold defect
  linarith only [pow_le_pow_left₀ d v.start 2]

theorem SquareAt.many (a : Trace F) (v : SquareAt F R α) (n : ℕ) :
    SquareAt F (2^n*R) α := by
  induction n with
  | zero => simpa using v
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact ih.next a

lemma sharp_drop (a : Trace F) (h : 0 < t) (b : 0 < x) (c : 0 < y)
    (u : loss F t x y ≤ ε) (j : ε ≤ 1/2) : 2*F t x y - F (2*t) x y ≤ 2*ε := by
  let d := F (2*t) x y - 2*F t x y
  have p : 0 ≤ -d := neg_nonneg.mpr (exp_le_one_iff.mp (cool_log a h b c))
  have q : 1/2 ≤ exp d := by
    change 1 - exp d ≤ ε at u
    linarith only [u,j]
  have r := mul_le_mul_of_nonneg_right (add_one_le_exp (-d)) (exp_pos d).le
  rw [← exp_add,neg_add_cancel,exp_zero] at r
  change 1 - exp d ≤ ε at u
  rw [← neg_sub]
  change -d ≤ _
  linarith only [mul_le_mul_of_nonneg_left q p,r,u]

lemma corner_drop (a : Trace F) (v : SquareAt F R α) (b : 0 < x) (c : 0 < y)
    (u : loss F R x y ≤ 4*defect F R) :
    2*F (2*R) x y - F (2*(2*R)) x y ≤ 128*defect F R ^ 2 := by
  have h := v.length
  have q := v.small
  have d : 0 ≤ defect F R := nonneg a h (by positivity) (by positivity)
  have j := pow_le_pow_left₀ (nonneg a h b c) u 2
  have w := (cooling a h b c (by linarith only [u,q])).trans
    (show 4*loss F R x y ^ 2 ≤ 64*defect F R ^ 2 by linarith only [j])
  have t := sharp_drop a (by positivity : 0 < 2*R) b c w
    (by linarith only [pow_le_pow_left₀ d q 2])
  linarith only [t]

#print axioms SquareAt.next
#print axioms SquareAt.many
#print axioms sharp_drop
#print axioms corner_drop

end YMCS.Five.Exterior.Slab
