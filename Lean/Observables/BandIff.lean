import BandNecessary

/-!
# The dyadic bare tests characterize each specified thermal multiplicity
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

lemma error_ge (h : 0 < t) (d : ℕ) (F : Box) :
    |mainCost F d t| ≤ error F d t := by
  unfold error
  exact le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_nonneg_right
      (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)) (by positivity)

theorem test_of_uniform (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (r : 0 < d) (h : 0 < R) (v : Uniform (box P R) z (log d)) :
    ∃ L b₀, Test g k d S L b₀ := by
  have q := error_tends h v
  obtain ⟨L,c⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and
    (q.eventually (gt_mem_nhds (by norm_num [cap] : 0 < cap))))
  obtain ⟨b,w⟩ := c L le_rfl
  have m (n) : L ≤ side L n :=
    le_mul_of_one_le_left b.le (one_le_pow₀ (by norm_num))
  refine ⟨L,(error (Stress.rect P) d) ∘ (side L),b,r,?_,
    fun n => (abs_nonneg _).trans (error_ge (side_pos b n) d _),
    fun n => (c _ (m n)).2.le,q.comp (side_top b),fun n => floor_error p a s (side_pos b n) d⟩
  have i : 0 < 2*L := by positivity
  haveI : (atShape S L (2*L) (2*L)).NeBot := thermal_samples s _ (cell_live b i i)
  have j := lt_of_le_of_lt ((le_abs_self _).trans (error_ge b d (Stress.rect P))) w
  exact ((limit_cost p a s b i i d).eventually (gt_mem_nhds j)).frequently.mono
    fun _ u => le_of_lt u

theorem test_iff (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (r : 0 < d) :
    (∃ R b₀, Test g k d S R b₀) ↔
      ∃ R z, 0 < R ∧ Uniform (box P R) z (log d) := by
  constructor
  · rintro ⟨R,b,u⟩
    have q := (u.chain p a s).stable p a 0
    rwa [show slide P 0 = P by funext x; simp [slide]] at q
  rintro ⟨R,z,h,v⟩
  exact test_of_uniform p a s r h v

#print axioms error_ge
#print axioms test_of_uniform
#print axioms test_iff

end YMCS.Five.Exterior.Slab.Band
