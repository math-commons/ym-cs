import OctaveRaw

/-!
# Bare characterization on one geometric sequence of squares
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.SquareSequence
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
open Band
variable {l d : ℕ} {S : ℝ}
variable {B C D e b u v w : ℝ}
variable {Y A : ℕ → ℝ}

def ThreeTraces (g : ℝ) (k : ℤ) (d : ℕ) (S R : ℝ) :=
  ∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, WindowAt g k d S (scale R n) e

theorem ThreeTraces.pins (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (r : 0 < R) (j : 0 < d) (u : ThreeTraces g k d S R) :
    Pins (Stress.rect P) d R := by
  refine ⟨r,j,Metric.tendsto_nhds.mpr ?_,Metric.tendsto_nhds.mpr ?_⟩
  · intro e h
    filter_upwards [u _ (half_pos h)] with n m
    rw [Real.dist_eq,sub_zero]
    exact lt_of_le_of_lt (m.limits p a s (scale_pos r n)).1 (half_lt_self h)
  intro e h
  filter_upwards [u _ (half_pos h)] with n m
  rw [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt (m.limits p a s (scale_pos r n)).2 (half_lt_self h)

lemma traces_of_uniform (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (r : 0 < R) (h : 0 < L) (v : Uniform (box P L) z (log d)) :
    ThreeTraces g k d S R := by
  have b : Tendsto (fun n => scale R n/2) atTop atTop := (scale_top r).atTop_div_const two_pos
  have i : 1/2 ≤ (2:ℝ) := by norm_num
  have t := (cost_tends h v le_rfl i i).comp b
  have f := (cost_tends h v (by norm_num : (1:ℝ)/2 ≤ 1) i i).comp b
  intro e q
  filter_upwards [t.eventually (gt_mem_nhds q),f.eventually (lt_mem_nhds (neg_neg_of_pos q))]
    with n m j
  simp only [Function.comp_apply,one_mul,show ∀ b : ℝ, 2*(b/2)=b by intro b; ring,
    show ∀ b : ℝ, (1/2)*(b/2)=b/4 by intro b; ring] at m j
  exact WindowAt.of_strict p a s (scale_pos r n) m j

theorem three_iff (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (r : 0 < R) (j : 0 < d) :
    ThreeTraces g k d S R ↔ ∃ L z, 0 < L ∧ Uniform (box P L) z (log d) := by
  constructor
  · intro u
    have w := (u.pins p a s r j).stable p a 0
    rwa [show slide P 0 = P by funext x; simp [slide]] at w
  rintro ⟨L,z,h,v⟩
  exact traces_of_uniform p a s r h v

theorem ThreeTraces.clovers (s : 0 < S) (r : 0 < R) (p : 0 < d)
    (v : ThreeTraces 1 l d S R) : ∃ α, Ranked l d α := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact (v.pins one_pos a s r p).clovers a

#print axioms ThreeTraces.pins
#print axioms traces_of_uniform
#print axioms three_iff
#print axioms ThreeTraces.clovers

end YMCS.Five.Exterior.Slab.SquareSequence
