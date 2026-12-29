import JointComparison
import OctaveChord

/-!
# Replacing the mixed spatial rectangle by three spatial squares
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
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
variable {u : ℝ}
variable {H J τ : ℝ} {A M U V : ℕ → ℝ}

def squareGuard (F : Box) (d : ℕ) (t : ℝ) :=
  (9*F t (2*t) (2*t) - F (2*(2*t)) t t - 2*F t (2*(2*t)) (2*(2*t)) -
    6*log d) * d * (2/3)

lemma square_guard (a : Trace F) (h : 0 < t) (d : ℕ) :
    squareGuard F d t ≤ combined F d t := by
  have i := mul_pos two_pos h
  have j := mul_pos two_pos i
  have u := SquareSequence.chord a h j h (by norm_num : (0:ℝ) < 1)
    (by norm_num : (1:ℝ) < 4) (by norm_num : (1:ℝ) ≤ 2) (by norm_num)
  rw [one_mul,show (4:ℝ)*t=2*(2*t) by ring,a.turn i j h,a.turn h j h,a.turn h h j,
    a.turn j j h] at u
  rw [squareGuard,combined_read a h]
  linarith only [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α:=ℝ) d)]

def tall : Shape := ![1,1,4]
def initial : Shape := ![2,2,1]
def extended : Shape := ![4,4,1]

def squareSample (g : ℝ) (k : ℤ) (d : ℕ) (o : Mesh S) :=
  (9*readLog g k (replicateSides initial o) - readLog g k (replicateSides tall o) -
    2*readLog g k (replicateSides extended o) - 6*log d) * d * (2/3)

lemma square_sample_limit (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (h : 0 < t) (d : ℕ) :
    Tendsto (squareSample g k d) (atShape S t t t) (𝓝 (squareGuard (Stress.rect P) d t)) := by
  have i := mul_pos two_pos h
  have j := mul_pos two_pos i
  have m : Tendsto (replicateSides initial) (atShape S t t t) (atShape S t (2*t) (2*t)) := by
    apply replicate_limit
    intro u
    fin_cases u <;> norm_num [initial] <;> rfl
  have y : Tendsto (replicateSides tall) (atShape S t t t) (atShape S (2*(2*t)) t t) := by
    apply replicate_limit
    intro u
    fin_cases u <;> norm_num [tall,ObservationGrid.cell]
    ring
  have z : Tendsto (replicateSides extended) (atShape S t t t)
      (atShape S t (2*(2*t)) (2*(2*t))) := by
    apply replicate_limit
    intro u
    fin_cases u <;> norm_num [extended,ObservationGrid.cell] <;> ring
  have b := mesh_log p a s (cell_live h i i) m
  have c := mesh_log p a s (cell_live j h h) y
  have f := mesh_log p a s (cell_live h j j) z
  have e : 9*relative P S (cell t (2*t) (2*t)) - relative P S (cell (2*(2*t)) t t) -
      2*relative P S (cell t (2*(2*t)) (2*(2*t))) =
      9*Stress.rect P t (2*t) (2*t) - Stress.rect P (2*(2*t)) t t -
      2*Stress.rect P t (2*(2*t)) (2*(2*t)) := by
    unfold relative slide Stress.rect
    simp [ObservationGrid.cell,massVol]
    ring
  rw [squareGuard,← e]
  exact (((((b.const_mul 9).sub c).sub (f.const_mul 2)).sub_const (6*log d)).mul_const
    (d:ℝ)).mul_const (2/3)

#print axioms square_guard
#print axioms square_sample_limit

end YMCS.Five.Exterior.Slab.Band
