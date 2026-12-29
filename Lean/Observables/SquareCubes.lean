import SquareIteration

/-!
# From the square defect to two cubes at a fixed multiple of the starting length
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y R S g z t ε : ℝ} {k : ℤ} {P : Period → ℝ}

lemma square_seed (a : Trace F) (h : 0 < t) (d : defect F t ≤ 1/14) :
    defect F (512*t) ≤ 1/10000 := by
  have w := square_decay a h d 9
  norm_num at w
  have b : (63/64:ℝ)^64 ≤ 3/8 := by norm_num
  rw [show 512 = 64*8 from rfl,pow_mul] at w
  exact w.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) b 8) (by norm_num)).trans (by norm_num))

lemma square_losses (a : Trace F) (h : 0 < t) (d : defect F t ≤ 1/10000) :
    loss F (2*t) (2*t) (2*t) ≤ 1/10000 ∧
    loss F (2*t) (2*t) (2*(2*t)) ≤ 2/10000 ∧
    loss F (2*t) (2*(2*t)) (2*(2*t)) ≤ 4/10000 := by
  have i : 0 < 2*t := by positivity
  have j : 0 < 2*(2*t) := by positivity
  have u : t ≤ 2*t := by linarith
  refine ⟨(longer a h i i u).trans d, (longer a h i j u).trans ((widen_once a h).trans ?_),
    (longer a h j j u).trans ((widen_square a h (by linarith only [d])).trans ?_)⟩
  · exact (stretch_mono d (by norm_num)).trans (by norm_num [stretch])
  · exact (twice_linear (by linarith only [d])).trans
      (by linarith only [d,sq_nonneg (defect F t)])

lemma pick_purity (P : Period → ℝ) (R t x y : ℝ) :
    purity (box P (t*R)) x y = 1 - loss (box P R) t (x*t) (y*t) := by
  simp only [purity,loss,miss,box,one_mul,sub_sub_cancel,mul_assoc]

theorem square_doubles (a : Trace (box P R)) (b : Trace (box P (1024*R)))
    (d : 13/14 ≤ purity (box P R) 2 2) :
    399/400 < doubleRatio (box P (1024*R)) := by
  have u : defect (box P R) 1 ≤ 1/14 := by
    unfold defect loss miss
    rw [mul_one]
    unfold purity at d
    linarith only [d]
  have w := square_seed a one_pos u
  rw [mul_one] at w
  obtain ⟨e,f,g⟩ := square_losses a (by norm_num : (0:ℝ)<512) w
  norm_num at e f g
  rw [three_identity b,pick_purity,pick_purity,pick_purity]
  norm_num
  have i : (9999:ℝ)/10000 ≤ 1 - loss (box P R) 1024 1024 1024 := by linarith only [e]
  have j : (9998:ℝ)/10000 ≤ 1 - loss (box P R) 1024 1024 2048 := by linarith only [f]
  have k : (9996:ℝ)/10000 ≤ 1 - loss (box P R) 1024 2048 2048 := by linarith only [g]
  exact lt_of_lt_of_le (by norm_num : (399:ℝ)/400 <
    (9999/10000)^4 * (9998/10000)^2 * (9996/10000))
    (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by norm_num) i 4)
      (pow_le_pow_left₀ (by norm_num) j 2) (sq_nonneg _)
      (by positivity)) k (by norm_num) (by positivity))

#print axioms square_seed
#print axioms square_losses
#print axioms pick_purity
#print axioms square_doubles

end YMCS.Five.Exterior.Slab
