import AspectConsecutive

/-!
# One common mesh for every finite list of consecutive scales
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
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

def spatial (n : ℕ) : ℕ+ := ⟨3^n,by positivity⟩
lemma cast_spatial (n : ℕ) : ((spatial n).val : ℝ) = 3^n := by simp [spatial]
def repeated (n : ℕ) (o : Mesh S) := replicateSides (fun _ => spatial n) o
def tower (n : ℕ) (o : Mesh S) := tube n (repeated n o)

lemma repeated_limit (S R : ℝ) (i : ℕ) :
    Tendsto (repeated i) (base S R) (base S (length R i)) := by
  apply replicate_limit
  intro j
  rw [cast_spatial]
  fin_cases j <;> rfl

lemma run_limit (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (u : 0 < R) (i : ℕ) :
    Tendsto (fun o => readLog g k (tower i o)) (base S R)
      (𝓝 (run (relative P S) R i)) :=
  mesh_log p a s (cell_live (period_pos u i) (long u i) (long u i))
    ((tube_limit S _ i).comp (repeated_limit S R i))

lemma tower_volume (n : ℕ) (o : Mesh S) :
    volumeRatio (tower n o) = ratio n * ((3^n)^3 * volumeRatio o) := by
  rw [tower,tube_volume]
  unfold volumeRatio repeated
  simp_rw [replicate_length,cast_spatial,Finset.prod_mul_distrib,Finset.prod_const]
  rw [Finset.card_univ,Fintype.card_fin,mul_div_assoc]
  rfl

lemma tower_next (n : ℕ) (o : Mesh S) :
    volumeRatio (tower (n+1) o) = 54 * volumeRatio (tower n o) := by
  rw [tower_volume,tower_volume,twice,pow_succ]
  ring

def sample (g : ℝ) (k : ℤ) (n : ℕ) (o : Mesh S) :=
  (54 * physicalLog g k (tower n o) - physicalLog g k (tower (n+1) o)) / 53

lemma exact_sample (p : 0 < g) (k : ℤ) (n : ℕ) (o : Mesh S) :
    sample g k n o = (54 * readLog g k (tower n o) - readLog g k (tower (n+1) o)) / 53 := by
  simp only [sample,readLog,subtract_log (positive_trace k) p,Complex.ofReal_re,log_exp,tower_next]
  rw [show referenceLog g k (tower n o) = referenceLog g k (tower (n+1) o) by rfl]
  ring

#print axioms cast_spatial
#print axioms repeated_limit
#print axioms run_limit
#print axioms tower_volume
#print axioms tower_next
#print axioms exact_sample

end YMCS.Five.Exterior.Slab.AlongTime
