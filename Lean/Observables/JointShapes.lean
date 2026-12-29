import JointConclusion

/-!
# Three bare partition functions with a common time length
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

def addColumn : Shape := ![1,2,1]
def addBoth : Shape := ![2,2,1]

def sample (g : ℝ) (k : ℤ) (d : ℕ) (o : Mesh S) :=
  (6*readLog g k o - readLog g k (replicateSides addColumn o) -
    readLog g k (replicateSides addBoth o) - 4*log d) * d

lemma combined_read (a : Trace F) (h : 0 < t) (d : ℕ) :
    combined F d t =
      (6*F t (2*t) (2*t) - F t (2*t) (2*(2*t)) - F t (2*(2*t)) (2*(2*t)) -
        4*log d) * d := by
  have i := mul_pos two_pos h
  have j := mul_pos two_pos i
  unfold combined cost
  rw [← a.turn h i i,a.turn j h i,a.turn i j h,a.turn j j h]
  ring

lemma sample_limit (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (h : 0 < t) (d : ℕ) :
    Tendsto (sample g k d) (atShape S t (2*t) (2*t)) (𝓝 (combined (Stress.rect P) d t)) := by
  have i := mul_pos two_pos h
  have j := mul_pos two_pos i
  have y : Tendsto (replicateSides addColumn) (atShape S t (2*t) (2*t))
      (atShape S t (2*t) (2*(2*t))) := by
    apply replicate_limit
    intro u
    fin_cases u <;> norm_num [addColumn] <;> rfl
  have z : Tendsto (replicateSides addBoth) (atShape S t (2*t) (2*t))
      (atShape S t (2*(2*t)) (2*(2*t))) := by
    apply replicate_limit
    intro u
    fin_cases u <;> norm_num [addBoth] <;> rfl
  have b := mesh_log p a s (cell_live h i i)
    (show Tendsto id (atShape S t (2*t) (2*t)) (atShape S t (2*t) (2*t)) from tendsto_id)
  have c := mesh_log p a s (cell_live h i j) y
  have f := mesh_log p a s (cell_live h j j) z
  rw [combined_read (raw_trace p a) h]
  have e : 6*relative P S (cell t (2*t) (2*t)) - relative P S (cell t (2*t) (2*(2*t))) -
      relative P S (cell t (2*(2*t)) (2*(2*t))) =
      6*Stress.rect P t (2*t) (2*t) - Stress.rect P t (2*t) (2*(2*t)) -
      Stress.rect P t (2*(2*t)) (2*(2*t)) := by
    unfold relative slide Stress.rect
    simp [ObservationGrid.cell,massVol]
    ring
  rw [← e]
  exact ((((b.const_mul 6).sub c).sub f).sub_const (4*log d)).mul_const (d:ℝ)

#print axioms combined_read
#print axioms sample_limit

end YMCS.Five.Exterior.Slab.Band
