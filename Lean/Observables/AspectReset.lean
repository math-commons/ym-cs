import AspectBoxes

/-!
# Bound the change of the subtracting cube by the same long-box comparison
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}

lemma reference (h : Trace F) (r : 6 ≤ K) :
    dens F (K/6) (K/6) (K/6) - dens F K K K ≤
      (6/K)*start F K + 2*cost F K := by
  have p : 0 < K := by linarith
  have q : 1 ≤ K/6 := by linarith
  have v := dens_anti h (one_pos.trans_le q) one_pos one_pos le_rfl q q
  have w := line h r le_rfl le_rfl (by linarith) (by linarith) le_rfl (by norm_num) q
    (by linarith)
  have d := cost_nn h (by linarith : 1 ≤ K)
  rw [diff_eq (one_pos.trans_le q) one_pos one_pos] at w
  apply le_of_mul_le_mul_right _ (show 0 < K/6 by positivity)
  rw [add_mul,mul_right_comm (6/K),show 6/K*(K/6) = 1 by field_simp]
  unfold start
  linarith only [w,mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ K/6),d]

lemma reset (P : Period → ℝ) (L : ℝ) (r : 0 < K) :
    start (box P (3*L)) (2*K) - diff (box P L) K 3 3 3 =
    dens (box P (3*L)) (2*K/6) (2*K/6) (2*K/6) - dens (box P (3*L)) (2*K) (2*K) (2*K) := by
  unfold start diff LimitRank.excess LimitRank.dens box
  rw [show 2*K/6*(3*L)=K*L by ring,one_mul]
  field_simp
  ring

lemma move (h : Trace (box P L)) (j : Trace (box P (3*L))) (r : 6 ≤ K) :
    (1-3/K)*start (box P (3*L)) (2*K) + delta (box P L) ≤
    start (box P L) K + 216*cost (box P L) K + 2*cost (box P (3*L)) (2*K) := by
  have a := reference j (by linarith : 6 ≤ 2*K)
  rw [← reset _ _ (by linarith : 0 < K),show 6/(2*K)=3/K by ring] at a
  linarith only [a,deficit h r]

#print axioms reference
#print axioms reset
#print axioms move

end YMCS.Five.Exterior.Slab.AlongTime
