import PeakWorkUniform
/-!
# Local quadratic energy differences with no total energy term
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}

variable {A₀ : (Axis → Uniform M) → Uniform M}

theorem Row.sup_bound (f : Row A₀ h K) (size : ∀ j, ‖F j‖ ≤ b) :
    ‖A₀ F‖ ≤ K*b := by
  obtain ⟨n,i,y,L,a,p,_,w,d⟩ := f
  have bp := (norm_nonneg _).trans (size 0)
  rw [d]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right w bp))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [norm_smul,Real.norm_eq_abs,mul_assoc]
  have e : ‖slide (y j) (F (i j))‖ ≤ b :=
    (pi_norm_le_iff_of_nonneg bp).mpr (fun x => (norm_le_pi_norm (F (i j)) (x+y j)).trans
      (size _))
  exact mul_le_mul_of_nonneg_left (e.trans (le_mul_of_one_le_left
    bp (one_le_pow₀ (p j)))) (abs_nonneg _)

lemma form_sub (h : ℝ) (F D E : Axis → Uniform M) :
    form P h F (D-E) = form P h F D - form P h F E := by
  simp only [form,pairing,Pi.sub_apply,pair_sub_right,sum_sub_distrib]

theorem SymmetricForm.compare (f : SymmetricForm P h) (c₀ : Coefficients P h K)
    (hh : 0 < h) (hk : 0 ≤ K) (hb : 0 ≤ b) (e : ∀ i, ‖F i‖ ≤ b)
    (d : ∀ i, ‖D i‖ ≤ b) (a : ∀ i, oneMass h ((F-D) i) ≤ r) :
    |quadratic P h F - quadratic P h D| ≤ 3*(K*b)*r := by
  have p : |form P h F (F-D)| ≤ 3*(K*b)*r :=
    pairing_bound hh (mul_nonneg hk hb) (fun i => (c₀ i).sup_bound e) a
  have q₀ : |form P h D (F-D)| ≤ 3*(K*b)*r :=
    pairing_bound hh (mul_nonneg hk hb) (fun i => (c₀ i).sup_bound d) a
  rw [form_sub] at p
  rw [form_sub,f D F] at q₀
  unfold quadratic
  rw [abs_le] at p q₀ ⊢
  constructor <;> linarith only [p.1,p.2,q₀.1,q₀.2]

#print axioms Row.sup_bound
#print axioms SymmetricForm.compare

end YMCS.Peak.Lattice
