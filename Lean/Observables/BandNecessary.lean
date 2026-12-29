import BandLattice

/-!
# Necessity on sufficiently large dyadic rectangles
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

lemma cost_tends (h : 0 < R) (v : Uniform (box P R) z (log d))
    (p : 1/2 ≤ t) (i : 1/2 ≤ x) (j : 1/2 ≤ y) :
    Tendsto (fun L => cost (Stress.rect P) d (t*L) (x*L) (y*L)) atTop (𝓝 0) := by
  have u := large_box v h p i j
  have w := large_box v h (show 1/2 ≤ 2*t by linarith) i j
  have q := ((((u.const_mul 2).sub w).sub_const (log d)).mul_const (d:ℝ))
  rw [show (2*log d-log d-log d)*(d:ℝ)=0 by ring] at q
  refine q.congr fun L => ?_
  unfold cost shifted box Stress.rect
  rw [mul_assoc (2:ℝ) t L]
  ring

def error (F : Box) (d : ℕ) (t : ℝ) :=
  |mainCost F d t| + |cost F d (2*t) t t| + |cost F d (2*t) t (2*t)| +
    |cost F d (2*t) (2*(2*t)) t| + 1/t

lemma error_tends (h : 0 < R) (v : Uniform (box P R) z (log d)) :
    Tendsto (error (Stress.rect P) d) atTop (𝓝 0) := by
  have w (t x y) (p : 1/2 ≤ t) (i : 1/2 ≤ x) (j : 1/2 ≤ y) := (cost_tends h v p i j).abs
  have i : (1:ℝ)/2 ≤ 1 := by norm_num
  have j : (1:ℝ)/2 ≤ 2 := by norm_num
  have k : (1:ℝ)/2 ≤ 2*2 := by norm_num
  have q := ((((w 1 2 2 i j j).add (w 2 1 1 j i i)).add
    (w 2 1 2 j i j)).add (w 2 _ 1 j k i)).add
    (tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop tendsto_id)
  unfold error
  simpa only [mainCost,abs_zero,add_zero,one_mul,mul_assoc,id_eq] using q

lemma Floor.of_lt (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (h : 0 < t) (i : 0 < x) (j : 0 < y) (k' : -b < cost (Stress.rect P) d t x y) :
    Floor g k d S t x y b := by
  haveI : (atShape S t x y).NeBot := thermal_samples s _ (cell_live h i j)
  exact ((limit_cost p a s h i j d).eventually (lt_mem_nhds k')).frequently.mono
    fun _ w => le_of_lt w

lemma floor_error (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (h : 0 < t) (d : ℕ) :
    Floors g k d S t (error (Stress.rect P) d t) := by
  have i : 0 < 2*t := by positivity
  have j : 0 < 2*(2*t) := by positivity
  have m : 0 < 1/t := by positivity
  let F := Stress.rect P
  have v := abs_nonneg (mainCost F d t)
  have f := neg_le_abs (cost F d (2*t) t t)
  have l := neg_le_abs (cost F d (2*t) t (2*t))
  have r := neg_le_abs (cost F d (2*t) (2*(2*t)) t)
  refine ⟨Floor.of_lt p a s i h h ?_,Floor.of_lt p a s i h i ?_,Floor.of_lt p a s i j h ?_⟩
  all_goals
    unfold error
    dsimp only [F] at v f l r
    linarith only [v,m,f,l,r,abs_nonneg (cost (Stress.rect P) d (2*t) t t),
      abs_nonneg (cost (Stress.rect P) d (2*t) t (2*t)),
      abs_nonneg (cost (Stress.rect P) d (2*t) (2*(2*t)) t)]

#print axioms cost_tends
#print axioms error_tends
#print axioms Floor.of_lt
#print axioms floor_error

end YMCS.Five.Exterior.Slab.Band
