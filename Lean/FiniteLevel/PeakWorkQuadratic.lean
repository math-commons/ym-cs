import PeakWorkPair
/-!
# Expansion at a background with exact cancellation of the odd terms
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

lemma form_add (h : ℝ) (F D E : Axis → Uniform M) :
    form P h F (D+E) = form P h F D + form P h F E := pairing_add _ _ _ _

lemma form_add_left (h : ℝ) (F D E : Axis → Uniform M) :
    form P h (F+D) E = form P h F E + form P h D E := by
  simp only [form,pairing,pair,Pi.add_apply,map_add,inner_add_left,sum_add_distrib]

lemma form_smul (h a : ℝ) (F E : Axis → Uniform M) :
    form P h F (a • E) = a*form P h F E := by
  simp only [form,pairing,pair,Pi.smul_apply,map_smul,real_inner_smul_right,mul_sum]

lemma form_smul_left (h a : ℝ) (F E : Axis → Uniform M) :
    form P h (a • F) E = a*form P h F E := by
  simp only [form,map_smul,pairing,pair,Pi.smul_apply,real_inner_smul_left,mul_sum]

theorem SymmetricForm.shift (f : SymmetricForm P h) (F E : Axis → Uniform M) :
    quadratic P h (F+E) - quadratic P h F = form P h F E + form P h E E/2 := by
  rw [quadratic,quadratic,form_add,form_add_left,form_add_left,f E F]
  ring

def approxField (F D H : Axis → Uniform M) (a : ℝ) := F + (a • D + a^2 • H)

theorem SymmetricForm.both (f : SymmetricForm P h) (F D H : Axis → Uniform M) (a : ℝ) :
    quadratic P h (approxField F D H a) + quadratic P h (approxField F D H (-a))
      - 2*quadratic P h F = a^2*(form P h D D + 2*form P h F H) + a^4*form P h H H := by
  unfold approxField
  rw [two_mul,add_sub_add_comm,f.shift,f.shift]
  simp only [form_add,form_add_left,form_smul,form_smul_left]
  ring

#print axioms SymmetricForm.shift
#print axioms SymmetricForm.both

end YMCS.Peak.Lattice
