import AspectEquivalent

/-!
# Exact common-cutoff cancellation for two replicated signed partition functions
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

def copies (n : ℕ) : ℕ+ := ⟨12*2^n,by positivity⟩
lemma cast_copies (n : ℕ) : ((copies n).val : ℝ) = ratio n := by
  simp [copies,ratio]
lemma ratio_pos (n : ℕ) : 0 < ratio n := by linarith only [tall n]

def tube (n : ℕ) (o : Mesh S) := replicateSides (timeCopies (copies n)) o
def cube (n : ℕ) (o : Mesh S) := replicateSides (fun _ => copies n) o

lemma tube_volume (n : ℕ) (o : Mesh S) : volumeRatio (tube n o) = ratio n * volumeRatio o := by
  rw [tube,time_volume,cast_copies]

lemma cube_volume (n : ℕ) (o : Mesh S) : volumeRatio (cube n o) = ratio n ^ 3 * volumeRatio o := by
  unfold volumeRatio cube
  simp_rw [replicate_length,cast_copies,Finset.prod_mul_distrib,Finset.prod_const]
  rw [Finset.card_univ,Fintype.card_fin]
  rw [mul_div_assoc]
  rfl

def reading (g : ℝ) (k : ℤ) (n : ℕ) (o : Mesh S) :=
  physicalLog g k (tube n o) - physicalLog g k (cube n o) / ratio n ^ 2

lemma cancel (p : 0 < g) (k : ℤ) (n : ℕ) (o : Mesh S) :
    reading g k n o = readLog g k (tube n o) - readLog g k (cube n o) / ratio n ^ 2 := by
  simp only [reading,readLog,subtract_log (positive_trace k) p,Complex.ofReal_re,log_exp,
    tube_volume,cube_volume]
  rw [show referenceLog g k (tube n o) = referenceLog g k (cube n o) by rfl]
  have h := ratio_pos n
  field_simp
  ring

#print axioms cast_copies
#print axioms ratio_pos
#print axioms tube_volume
#print axioms cube_volume
#print axioms cancel

end YMCS.Five.Exterior.Slab.AlongTime
