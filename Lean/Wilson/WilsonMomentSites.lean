import WilsonMomentAtoms
/-!
# A padded subgrid and both reflected forms from the centered continuum kernel
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {n : ℕ} {F : ℕ → ℝ}

def width (n : ℕ) := (2*(n:ℝ)+6)
def time (n j : ℕ) := ((j:ℝ)+3)/width n

lemma width_pos (n : ℕ) : 0 < width n := by unfold width; positivity
lemma center_time (n : ℕ) : time n n = 1/2 := by
  rw [time,div_eq_div_iff (width_pos _).ne' (by norm_num : (2:ℝ) ≠ 0),width]
  ring

def row (G : ℝ → ℝ) (n j : ℕ) := G (time n j)-1

lemma pos_of_wall {A : Mat I} (p : YMCS.Marked.LinkRP.formPositive (fun i j => A i j)) :
    A.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    rw [conjTranspose_apply,Complex.star_def]
    exact (YMCS.Marked.LinkRP.adjoint_entry p j i).symm
  intro z
  refine (p (fun i => conj (z i))).trans_eq ?_
  simp only [starRingEnd_apply,Pi.star_apply,dotProduct,mulVec,star_star,
    mul_sum,mul_assoc,mul_comm]

theorem wall_at {G : ℝ → ℝ} (p : Centered G) (n b m : ℕ) (h : 2*m+b ≤ 2*n+4) :
    (hankel (row G n) b m).PosSemidef := by
  let x := fun i : Fin m => ((i.val:ℝ)+((b:ℝ)+3)/2)/width n
  have z (i : Fin m) : x i ∈ Set.Ioo (0:ℝ) (1/2) := by
    have g : 2*(i.val:ℝ)+b ≤ 2*n+2 := by exact_mod_cast (show 2*i.val+b ≤ 2*n+2 by omega)
    unfold x
    exact ⟨div_pos (by positivity) (width_pos _),
      (div_lt_iff₀ (width_pos _)).mpr (by unfold width; linarith only [g])⟩
  have f (i j : Fin m) : x i+x j=time n (i.val+j.val+b) := by
    unfold x time
    push_cast
    ring
  apply pos_of_wall
  have a := p x z
  simp_rw [f] at a
  simpa only [hankel,of_apply,row,Complex.ofReal_sub,Complex.ofReal_one] using a

theorem good {G : ℝ → ℝ} (p : Centered G) (n : ℕ) : Good (row G n) n :=
  ⟨wall_at p _ _ _ (by omega),wall_at p _ _ _ (by omega)⟩

#print axioms width_pos
#print axioms center_time
#print axioms pos_of_wall
#print axioms wall_at
#print axioms good
end YMCS.Torus.WilsonLoop.Profile.Quadrature
