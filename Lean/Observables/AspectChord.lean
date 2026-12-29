import AspectPressure

/-!
# A one-sided increment estimate from the distant end of a chord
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

lemma line (h : Trace F) (r : 6 ≤ K) (i : 1 ≤ x) (j : 1 ≤ y)
    (m : x ≤ K) (n : y ≤ K) (p : 1 ≤ u) (q : u ≤ 3) (l : u ≤ v) (k : v ≤ K) :
    diff F K v x y ≤ diff F K u x y + 2*(v-u)*(x*y)*cost F K := by
  have p₀ := one_pos.trans_le p
  have i₀ := one_pos.trans_le i
  have j₀ := one_pos.trans_le j
  have z := SquareSequence.chord h one_pos i₀ j₀ p₀ (by linarith : u < K) l k
  simp only [mul_one] at z
  have a : (K-u)*(diff F K v x y - diff F K u x y) ≤
      (v-u)*(diff F K K x y - diff F K u x y) := by
    unfold diff LimitRank.excess
    linarith only [z]
  have b := positive h p₀ i₀ j₀ (l.trans k) m n
  have d := long_end h (by linarith : 0 < K) i j
  have e := cost_nn h (by linarith : 1 ≤ K)
  apply sub_le_iff_le_add'.mp
  apply le_of_mul_le_mul_left _ (by linarith : 0 < K-u)
  refine a.trans (le_trans (mul_le_mul_of_nonneg_left
    (show diff F K K x y - diff F K u x y ≤ x*y*(K*cost F K) by linarith only [b,d])
    (sub_nonneg.mpr l)) ?_)
  have m₀ := mul_le_mul_of_nonneg_right (show K ≤ 2*(K-u) by linarith only [q,r])
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr l) (mul_pos i₀ j₀).le) e)
  linarith only [m₀]

lemma near_line (h : Trace F) (r : 6 ≤ K) (i : 1 ≤ x) (j : 1 ≤ y)
    (m : x ≤ 3) (n : y ≤ 3) (p : 1 ≤ u) (l : u ≤ v) (k : v ≤ 3) :
    diff F K v x y ≤ diff F K u x y + 36*cost F K := by
  have b := line h r i j (by linarith) (by linarith) p (l.trans k) l (by linarith)
  have t : 2*(v-u)*(x*y) ≤ 2*2*(3*3) := by
    have := one_pos.trans_le i
    have := one_pos.trans_le j
    gcongr
    linarith
  exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith only [t])
    (cost_nn h (by linarith : 1 ≤ K))))

#print axioms line
#print axioms near_line

end YMCS.Five.Exterior.Slab.AlongTime
