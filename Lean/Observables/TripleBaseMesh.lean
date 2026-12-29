import TripleBaseLimit

/-!
# Time replication with two spatial squares on a common mesh
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {H : ℝ} {W : Spectrum (Stress.rect Q)} {o : Mesh S}

def wideTube (j : ℕ) (o : Mesh S) := replicateSides ![3,3,copies j] o

lemma wide_volume (j : ℕ) (o : Mesh S) :
    volumeRatio (wideTube j o) = 9*ratio j*volumeRatio o := by
  unfold wideTube volumeRatio
  rw [Fin.prod_univ_three,Fin.prod_univ_three,replicate_length,replicate_length,replicate_length]
  change (↑(3:ℕ)*lengths o 0)*(↑(3:ℕ)*lengths o 1)*(((copies j).val:ℝ)*lengths o 2) /
    (o.a*o.ref.val)^3 = _
  rw [cast_copies]
  push_cast
  ring

lemma wide_limit (S L : ℝ) (j : ℕ) :
    Tendsto (wideTube j) (base S L) (Band.atShape S (ratio j*L) (3*L) (3*L)) := by
  apply replicate_limit
  intro i
  fin_cases i <;> norm_num [ObservationGrid.cell,cast_copies]

def compute (K H x y z : ℝ) := x-y/H+coefficient K*((y-z/9)/H)

def weighted (g : ℝ) (k : ℤ) (K : ℝ) (j : ℕ) (o : Mesh S) :=
  compute K (ratio j) (physicalLog g k o) (physicalLog g k (tube j o))
    (physicalLog g k (wideTube j o))

lemma weighted_cancel (p : 0 < g) (k : ℤ) (K : ℝ) (j : ℕ) (o : Mesh S) :
    weighted g k K j o = compute K (ratio j) (readLog g k o) (readLog g k (tube j o))
      (readLog g k (wideTube j o)) := by
  simp only [weighted,compute,readLog,subtract_log (positive_trace k) p,
    Complex.ofReal_re,log_exp,tube_volume,wide_volume]
  rw [show referenceLog g k (tube j o) = referenceLog g k o from rfl,
    show referenceLog g k (wideTube j o) = referenceLog g k o from rfl]
  have h := ratio_pos j
  field_simp
  ring

#print axioms wide_volume
#print axioms wide_limit
#print axioms weighted_cancel

end YMCS.Five.Exterior.Slab.AlongTime.Window
