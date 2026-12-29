import AspectReset

/-!
# A bounded multiplier absorbs all changes of the reference pressure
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

def potential (F : Box) (K : ℝ) := (1+12/K)*start F K

lemma potential_ge (h : Trace F) (r : 12 ≤ K) : start F K ≤ potential F K := by
  have p : 0 < K := by linarith
  exact le_mul_of_one_le_left (start_nn h (by linarith : 1 ≤ K))
    (le_add_of_nonneg_right (by positivity))

lemma positive_weight (h : Trace F) (r : 12 ≤ K) : 0 ≤ potential F K :=
  (start_nn h (by linarith : 1 ≤ K)).trans (potential_ge h r)

lemma multiplier (r : 12 ≤ K) : 1+12/(2*K) ≤ (1+12/K)*(1-3/K) := by
  have p : 0 < K := by linarith
  field_simp
  linarith only [r]

theorem step (h : Trace (box P L)) (j : Trace (box P (3*L))) (r : 12 ≤ K)
    (b : 0 ≤ delta (box P L)) :
    potential (box P (3*L)) (2*K) + delta (box P L) ≤
      potential (box P L) K + (432*cost (box P L) K + 4*cost (box P (3*L)) (2*K)) := by
  have p : 0 < K := by linarith
  have w : 1 ≤ 1+12/K := le_add_of_nonneg_right (by positivity)
  have u : 1+12/K ≤ 2 := by
    have a : 12/K ≤ 1 := (div_le_one p).mpr r
    linarith
  have a := mul_le_mul_of_nonneg_left (move h j (by linarith : 6 ≤ K)) (zero_le_one.trans w)
  have i := mul_le_mul_of_nonneg_right (multiplier r) (start_nn j (by linarith : 1 ≤ 2*K))
  have x := mul_le_mul_of_nonneg_right u (cost_nn h (by linarith : 1 ≤ K))
  have y := mul_le_mul_of_nonneg_right u (cost_nn j (by linarith : 1 ≤ 2*K))
  unfold potential
  linarith only [a,i,x,y,le_mul_of_one_le_left b w]

lemma intercept (h : Trace F) (r : 12 ≤ K) : logB F ≤ 3/2*potential F K := by
  have u := positive h one_pos one_pos (by norm_num : (0:ℝ)<3)
    (by linarith : 1 ≤ K) (by linarith) (by linarith)
  have v := potential_ge h r
  unfold logB
  unfold start diff LimitRank.excess at v u
  linarith only [v,u]

#print axioms potential_ge
#print axioms positive_weight
#print axioms multiplier
#print axioms step
#print axioms intercept

end YMCS.Five.Exterior.Slab.AlongTime
