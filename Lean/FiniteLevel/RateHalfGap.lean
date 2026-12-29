import RateHalfPath
/-!
# The half-unit lower bound at ninety percent purity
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
def halfRate (R : ℝ) := 25/(R*span halfPath)

lemma half_pos : 0 < span halfPath := by
  have a : 0 < numer halfPath := by decide
  have b : 0 < denom halfPath := by decide
  rw [span_eq]
  exact div_pos (by exact_mod_cast a) (by exact_mod_cast b)

lemma half_strict (h : 0 < R) : 1/(2*R) < halfRate R := by
  have p := half_pos
  rw [halfRate,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_lt_mul_of_pos_left half_scale h]

theorem half (h : Trace F) (c : 0 < R) (w : Slab.defect F R ≤ 1/10) :
    SquareAt F (R*span halfPath) (halfRate R) := by
  have b : 1/10 ≤ 1 - powerPair 2 (ratio 1000000000000000000 55728100000000000) := by
    rw [square_ratio (by decide) (by decide)]
    norm_num
  obtain ⟨j,g⟩ := extend (by decide) half_pass h c (square_start (w.trans b))
  have p := mul_pos c j
  refine ⟨p,div_pos (by norm_num) p,g.trans ?_,g.trans ?_⟩
  · norm_num [ratio]
  rw [neg_mul,halfRate,div_mul_cancel₀ _ p.ne']
  exact endpoint 25 (by norm_num) (by norm_num [ratio])

theorem ninety (j : 0 < S) (c : 0 < R) (v : Input l S R (9/10)) :
    ∃ μ, 1/(2*R) < μ ∧ Certified l μ := by
  have p : Gives (1/9) (25/span halfPath) := by
    intro F t a b g
    norm_num at g
    rw [show 25/span halfPath/t = halfRate t by unfold halfRate; ring]
    exact ⟨_,half a b (by linarith)⟩
  have e := Gives.apply p j c (by norm_num) v
  rw [show 25/span halfPath/R = halfRate R by unfold halfRate; ring] at e
  exact ⟨_,half_strict c,e⟩

#print axioms half_strict
#print axioms half
#print axioms ninety
end YMCS.Marked.FiniteLevel.Rectangle.Quant
