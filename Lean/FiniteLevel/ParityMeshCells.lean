import ParityDiffNormalization
/-!
# Midpoint cells for the antiperiodic fermion momenta

Center the cube on zero. The grid used in the finite Wilson trace
agrees up to the half-period permutation on even meshes.
-/
set_option autoImplicit false
noncomputable section
open Finset Real MeasureTheory Filter
open scoped Classical ComplexConjugate Topology
namespace YMCS.Curvature.Block.Wilson.Quadrature
open YMCS.Terminal.Band hiding volume
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus
open Bloch
variable {L : ℕ+}

def radius (L : ℕ+) := π / L
def center (k : Grid L) : Triple := fun a => q k a - π
def cell (k : Grid L) : Set Triple :=
  Set.pi Set.univ fun a => Set.Ico (center k a - radius L) (center k a + radius L)

lemma positive (L : ℕ+) : 0 < radius L := by unfold radius; positivity

lemma width (L : ℕ+) : 2 * radius L * L = 2 * π := by
  have h : (0:ℝ) < L := by positivity
  rw [radius]
  field_simp

lemma position (k : Grid L) (a : Axis) :
    center k a = (1 + 2 * (pitchOf k a:ℝ)) * radius L - π := by
  rw [center,q,radius,mul_div_assoc]

lemma pitch_bound (k : Grid L) (a : Axis) : pitchOf k a < L.val := by
  fin_cases a
  · exact k.1.isLt
  · exact k.2.1.isLt
  · exact k.2.2.isLt

lemma center_mem (k : Grid L) : center k ∈ cell k := by
  intro a _
  exact ⟨sub_le_self _ (positive L).le,lt_add_of_pos_right _ (positive L)⟩

lemma cell_subset (k : Grid L) : cell k ⊆ box := by
  intro x h
  have t (a : Axis) : -π ≤ x a ∧ x a ≤ π := by
    have u := (h a (Set.mem_univ _)).1
    have v := (h a (Set.mem_univ _)).2
    rw [position] at u v
    have g : (pitchOf k a:ℝ) + 1 ≤ L := by exact_mod_cast pitch_bound k a
    constructor
    · nlinarith only [u,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (pitchOf k a)) (positive L).le]
    nlinarith only [v,mul_le_mul_of_nonneg_right g (positive L).le,width L]
  exact ⟨fun a => (t a).1,fun a => (t a).2⟩

lemma cell_dist (k : Grid L) {x : Triple} (h : x ∈ cell k) :
    dist x (center k) ≤ radius L := by
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (positive L).le).mpr
  intro a
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  have u := h a (Set.mem_univ _)
  constructor <;> linarith only [u.1,u.2]

lemma cell_disjoint (L : ℕ+) : Pairwise (fun i j : Grid L => Disjoint (cell i) (cell j)) := by
  intro i j e
  rw [Set.disjoint_left]
  intro x u v
  have lt {i j : Grid L} (hi : x ∈ cell i) (hj : x ∈ cell j) (a : Axis) :
      pitchOf i a ≤ pitchOf j a := by
    by_contra! g
    have b : (pitchOf j a:ℝ)+1 ≤ pitchOf i a := by exact_mod_cast g
    have r := (hi a (Set.mem_univ _)).1
    have s := (hj a (Set.mem_univ _)).2
    rw [position] at r s
    nlinarith only [r,s,mul_le_mul_of_nonneg_right b (positive L).le]
  have eq (a : Axis) := le_antisymm (lt u v a) (lt v u a)
  exact e (Prod.ext (Fin.ext (eq 0)) (Prod.ext (Fin.ext (eq 1)) (Fin.ext (eq 2))))

lemma cell_meas (k : Grid L) : MeasurableSet (cell k) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma cell_size (k : Grid L) : volume.real (cell k) = (2 * radius L)^3 := by
  have h := positive L
  rw [Measure.real,cell,Real.volume_pi_Ico_toReal (fun a => by linarith)]
  simp only [Fin.prod_univ_three]
  ring

#print axioms cell_subset
#print axioms cell_dist
#print axioms cell_disjoint
#print axioms cell_size
end YMCS.Curvature.Block.Wilson.Quadrature
end
