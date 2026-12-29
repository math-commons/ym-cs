import RateHalfGap
/-!
# Fivefold improvements at the two certified rectangle thresholds
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Rectangle.Quant
open Torus Torus.ShortTrace Torus.ObservationGrid
open Five Five.Exterior Five.Exterior.LimitRank Five.Exterior.Slab InfiniteBox
open Stress.Time (share scale_list tail_power)
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
variable {l d : ℕ} {S : ℝ}
variable {a b c h p q r u v w : ℝ}

variable {m d₀ A B C H D E G U : ℝ}
lemma compose (d : Test v y) (e : 1-1/(1+x) ≤ v) :
    Gives x (25/span halfPath/y) := by
  intro F R h c g
  rw [show 25/span halfPath/y/R = halfRate (R*y) by unfold halfRate; ring]
  exact ⟨_,half h (mul_pos c d.pos) (d.run h c (g.trans e))⟩

lemma strict (d : Test v y) (e : y ≤ z) (p : 0 < R) :
    1/(2*z*R) < 25/span halfPath/y/R := by
  have q := d.pos
  have j := q.trans_le e
  have b : 1/(2*z*R) ≤ 1/(2*(R*y)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [mul_le_mul_of_nonneg_right e p.le]
  exact b.trans_lt ((half_strict (mul_pos p q)).trans_eq (by unfold halfRate; ring))

theorem fine (j : 0 < S) (p : 0 < R) (b : Input l S R (500/571)) :
    ∃ μ, 1/(104*R) < μ ∧ Certified l μ := by
  refine ⟨_,?_,Gives.apply (compose (x:=71/500) fine_test (by norm_num)) j p (by norm_num) b⟩
  convert strict fine_test fine_scale p using 1
  norm_num

theorem quick (j : 0 < S) (p : 0 < R) (b : Input l S R (50/57)) :
    ∃ μ, 1/(14*R) < μ ∧ Certified l μ := by
  refine ⟨_,?_,Gives.apply (compose (x:=7/50) quick_test (by norm_num)) j p (by norm_num) b⟩
  convert strict quick_test quick_scale p using 1
  norm_num

theorem copies (a : Candidate 1 l P) (p : 0 < d)
    (h : Copies (Stress.rect (relative P 1)) d) (c : 0 < R)
    (j : 500/571 ≤ (d:ℝ) * purity (box P R) 2 2) :
    ∃ μ, 1/(104*R) < μ ∧ Ranked l d μ := by
  refine ⟨_,?_,Gives.copies (compose (x:=71/500) fine_test (by norm_num)) a p h c ((by norm_num : 1/(1+71/500:ℝ) ≤ 500/571).trans j)⟩
  convert strict fine_test fine_scale c using 1
  norm_num

#print axioms compose
#print axioms strict
#print axioms fine
#print axioms quick
#print axioms copies
end YMCS.Marked.FiniteLevel.Rectangle.Quant
