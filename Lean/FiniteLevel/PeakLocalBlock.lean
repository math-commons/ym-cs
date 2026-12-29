import PeakLocalPoincare
/-!
# Translation cubes with the exact cardinality and an explicit word length
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}

def corner (M : Shape) (z : Axis → Fin n) : Site M :=
  fun i => ((z i).val : ZMod (M i).val)

def block (M : Shape) (n : ℕ) := univ.image (corner (n:=n) M)

theorem block_card (wide : ∀ i, n ≤ (M i).val) :
    (block M n).card = n^3 := by
  have inj : Function.Injective (corner (n:=n) M) := by
    intro z w e
    funext i
    apply Fin.ext
    have a := congrArg ZMod.val (congrFun e i)
    simpa only [corner,ZMod.val_natCast,Nat.mod_eq_of_lt ((z i).isLt.trans_le (wide i)),
      Nat.mod_eq_of_lt ((w i).isLt.trans_le (wide i))] using a
  simp [block,card_image_of_injective _ inj,Axis]

lemma offset_append (M : Shape) (a b : List Axis) :
    offset M (a++b) = offset M a + offset M b := by
  induction a with
  | nil => simp [offset]
  | cons i z ih => rw [List.cons_append,offset,ih,offset,add_assoc]

lemma offset_axis (M : Shape) (i : Axis) (n : ℕ) (j : Axis) :
    offset M (List.replicate n i) j = if i = j then (n : ZMod (M j).val) else 0 := by
  induction n with
  | zero => simp [offset]
  | succ n ih =>
    rw [List.replicate_succ,offset,Pi.add_apply,ih]
    by_cases e : i = j
    · subst i
      simp [Prediction.d,add_comm]
    · simp [Prediction.d,e]

theorem block_reach (hh : 0 < h) (hy : y ∈ block M n) :
    Reach h (3*(n*h)) y := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp hy
  refine ⟨List.replicate (z 0).val 0 ++ List.replicate (z 1).val 1 ++
    List.replicate (z 2).val 2,?_,?_⟩
  · funext i
    fin_cases i <;> simp [offset_append,offset_axis,corner] <;> rfl
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hh.le
  simp only [List.length_append,List.length_replicate]
  exact_mod_cast (show (z 0).val+(z 1).val+(z 2).val ≤ 3*n by omega)

#print axioms block_card
#print axioms block_reach

end YMCS.Peak.Lattice
