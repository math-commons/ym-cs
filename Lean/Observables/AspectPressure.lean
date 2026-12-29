import JointSquareIff

/-!
# Compare a long torus with a cube of the same time length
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

def diff (F : Box) (K : ℝ) := LimitRank.excess F (dens F K K K)
def start (F : Box) (K : ℝ) := diff F K 1 1 1
def cost (F : Box) (K : ℝ) := diff F K K 1 1 / K

lemma diff_eq (p : 0 < t) (i : 0 < x) (j : 0 < y) (K : ℝ) (F : Box) :
    diff F K t x y = (dens F t x y-dens F K K K)*(t*x*y) := by
  unfold diff LimitRank.excess LimitRank.dens
  rw [sub_mul,div_mul_cancel₀ _ (by positivity)]

lemma positive (h : Trace F) (p : 0 < t) (i : 0 < x) (j : 0 < y)
    (r : t ≤ K) (s : x ≤ K) (v : y ≤ K) : 0 ≤ diff F K t x y := by
  rw [diff_eq p i j]
  exact mul_nonneg (sub_nonneg.mpr (dens_anti h p i j r s v)) (by positivity)

lemma start_nn (h : Trace F) (r : 1 ≤ K) : 0 ≤ start F K :=
  positive h one_pos one_pos one_pos r r r

lemma cost_nn (h : Trace F) (r : 1 ≤ K) : 0 ≤ cost F K :=
  div_nonneg (positive h (one_pos.trans_le r) one_pos one_pos le_rfl r r) (one_pos.trans_le r).le

lemma cost_eq (p : 0 < K) (F : Box) :
    cost F K = (F K 1 1 - F K K K / K^2) / K := by
  rw [cost,diff,LimitRank.excess,LimitRank.dens]
  field_simp

lemma long_end (h : Trace F) (p : 0 < K) (i : 1 ≤ x) (j : 1 ≤ y) :
    diff F K K x y ≤ x*y*(K*cost F K) := by
  have w := dens_anti h p one_pos one_pos le_rfl i j
  rw [cost,mul_div_cancel₀ _ p.ne',diff_eq p (one_pos.trans_le i) (one_pos.trans_le j),
    diff_eq p one_pos one_pos]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub w le_rfl)
    (mul_nonneg (mul_nonneg p.le (one_pos.trans_le i).le) (one_pos.trans_le j).le)).trans_eq (by ring)

#print axioms diff_eq
#print axioms positive
#print axioms start_nn
#print axioms cost_nn
#print axioms cost_eq
#print axioms long_end

end YMCS.Five.Exterior.Slab.AlongTime
