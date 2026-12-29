import PeakShiftAverage
/-!
# Smoothing pays one factor of the lattice spacing per displaced link
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace YMCS.Peak.Shift
variable {I E : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S T : E ≃ₗᵢ[ℝ] E} {A : I → E ≃ₗᵢ[ℝ] E} {v : I → E} {x y : E}
variable {h u m c b r t : ℝ}
variable {J K : E →ₗ[ℝ] E} {n k : ℕ} {a d q : ℝ}
def along (A : I → E ≃ₗᵢ[ℝ] E) (w : List (I × Bool)) (x : E) :=
  w.foldr (fun p y => if p.2 then (A p.1).symm y else A p.1 y) x

omit [Fintype I] in
lemma along_norm (A : I → E ≃ₗᵢ[ℝ] E) (w : List (I × Bool)) (x : E) :
    ‖along A w x‖ = ‖x‖ := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases p with ⟨i,y⟩
    cases y <;> simp [along] at ih ⊢ <;> exact ih

lemma pulled (hh : 0 < h) (p : Slides h S J b) (q : Regular h S J m) (x : E) :
    ‖J (S x) - J x‖ ≤ h*(b+m)*‖x‖ := by
  have e : J (S x) - J x = h • J (diff h S x) := by
    rw [diff_eq,D,map_smul,smul_inv_smul₀ hh.ne',map_sub]
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos hh,mul_assoc,add_mul]
  refine mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ (diff h S (J x))).trans ?_) hh.le
  rw [norm_sub_rev]
  exact add_le_add (p _) (q _)

omit [Fintype I] in
theorem Averager.path (p : Averager h A J b m) (hh : 0 < h)
    (w : List (I × Bool)) (x : E) :
    ‖J (along A w x) - J x‖ ≤ w.length * (h*(b+m)*‖x‖) := by
  induction w with
  | nil => simp [along]
  | cons a w ih =>
    rcases a with ⟨i,d⟩
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ (h*(b+m)*‖x‖)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (J (along A w x)) _).trans
      (add_le_add ?_ ih)
    rw [← along_norm A w x]
    cases d
    · exact pulled hh (p.moved i) (p.deriv i) _
    exact pulled hh (p.back.moved i) (p.back.deriv i) _

#print axioms pulled
#print axioms Averager.path

end YMCS.Peak.Shift
