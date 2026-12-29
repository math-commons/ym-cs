import BulkBoxLattice

/-!
# The actual reference-normalized log partition function per physical volume
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Pressure
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {ι I : Type*} [LinearOrder I] {J : Filter ι} {v₀ : I → ℝ} {D : I → I → I → ℝ}
variable {a₀ t₀ t₁ t₂ t₃ x₀ y₀ x₁ y₁ : I}
variable {β : ℝ}

variable {q : Mesh S} {G : ι → Mesh S} {M : ι → ℕ} {α₀ : Axis}
open Torus.Bridge.Chart (dim)

def size (q : Mesh S) (i : Axis) := (q.sides i).val

def calibrated (g : ℝ) (k : ℤ) (q : Mesh S) (t x y : ℕ) :=
  perSite (beta g q.a) k t x y / q.a^3 - referenceLog g k q / (q.a*q.ref.val)^3

def infiniteLattice (g : ℝ) (k : ℤ) (q : Mesh S) :=
  latticePressure (beta g q.a) k / q.a^3 - referenceLog g k q / (q.a*q.ref.val)^3

def observed (g : ℝ) (k : ℤ) (q : Mesh S) := readLog g k q / massVol (lengths q)

lemma dimension (q : Mesh S) : dim (size q 2) (size q 0) (size q 1) = q.sides := by
  funext j
  apply Subtype.ext
  fin_cases j
  · exact length_val (q.sides 0).pos
  · exact length_val (q.sides 1).pos
  exact length_val (q.sides 2).pos

lemma per_volume (p : 0 < g) (k : ℤ) (q : Mesh S) :
    observed g k q = calibrated g k q (size q 2) (size q 0) (size q 1) := by
  have h : ∏ i, lengths q i = massVol (lengths q) := by
    rw [Fin.prod_univ_three,massVol]
    ring
  simp only [observed,readLog,subtract_log (positive_trace k) p,Complex.ofReal_re,log_exp,
    volumeRatio,h,calibrated,perSite,Stress.leafLog,dimension,physicalLog]
  have a := q.pos
  have i (j : Axis) : (0:ℝ) < size q j := two_pos_nat (q.counts j)
  have y : massVol (lengths q) = q.a^3*((size q 2:ℝ)*size q 0*size q 1) := by
    unfold massVol lengths size; ring
  rw [y,sub_div,div_mul_eq_div_div_swap]
  have v := i 0
  have w := i 1
  have u := i 2
  have d : (0:ℝ) < q.ref.val := two_pos_nat q.ref_count
  field_simp

lemma positive_beta (p : 0 < g) (q : Mesh S) : 0 ≤ beta g q.a :=
  (div_pos (by norm_num : (0:ℝ)<4) (mul_pos q.pos p)).le

#print axioms dimension
#print axioms per_volume
#print axioms positive_beta

end YMCS.Five.Exterior.Slab.AlongTime.Pressure
