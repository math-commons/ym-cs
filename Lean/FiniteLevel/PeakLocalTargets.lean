import PeakLocalTranslate
/-!
# Packing all translated endpoints into a single ball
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

lemma Reach.hit (f : Radial ρ h) (d : Reach h R y) (a : ρ x ≤ s) :
    ρ (x+y) ≤ s+R := by
  obtain ⟨z,rfl,b⟩ := d
  exact (f.end_le x z).trans (add_le_add a b)

lemma cut_cost (v : Uniform M) (x : Site M) (a : |χ x| ≤ 1) :
    ‖cut χ v x‖^2 ≤ ‖v x‖^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [cut_at,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) a

lemma targets (f : Radial ρ h) (cutoff : ∀ x, |χ x| ≤ 1) (v : Uniform M)
    (d : ∀ y ∈ T, Reach h R y) (a : ρ x ≤ s) :
    ∑ y ∈ T, ‖cut χ v (x+y)‖^2 ≤ mass ρ (s+R) v := by
  refine (sum_le_sum (s:=T) (fun y _ => cut_cost v (x+y) (cutoff _))).trans ?_
  let B := T.image (fun y => x+y)
  have inj : Set.InjOn (fun y => x+y) (T : Set (Site M)) :=
    fun _ _ _ _ e => add_left_cancel e
  have sub : B ⊆ zone ρ (s+R) := by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨mem_univ _,Reach.hit f (d y hy) a⟩
  unfold mass
  have hi := sum_le_sum_of_subset_of_nonneg (f:=fun u => ‖v u‖^2) sub
    (fun _ _ _ => sq_nonneg _)
  unfold B at hi
  rw [sum_image inj] at hi
  exact hi

theorem pile_sum (f : Radial ρ h) (cutoff : ∀ x, |χ x| ≤ 1) (v : Uniform M)
    (d : ∀ y ∈ T, Reach h R y) (a : ∀ x ∈ A, ρ x ≤ s) :
    ∑ y ∈ T, pile A (cut χ v) y ≤ A.card * mass ρ (s+R) v := by
  unfold pile
  rw [sum_comm]
  exact (sum_le_sum fun x hx => targets f cutoff v d (a x hx)).trans_eq
    (by simp [nsmul_eq_mul])

#print axioms pile_sum

end YMCS.Peak.Lattice
