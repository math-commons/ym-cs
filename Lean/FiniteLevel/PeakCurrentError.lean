import PeakCurrentShort
/-!
# Separating the three errors in the local action difference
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
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}

def work (paths : Axis → List (Tap Axis)) (U W : Field M) :=
  -(∑ i, ∑ x, ⟪current U 1 (fieldResponse paths U) i x,spin U W i x⟫)

lemma pairing_sub (h : ℝ) (F D E : Axis → Uniform M) :
    pairing h F (D-E) = pairing h F D - pairing h F E := by
  simp only [pairing,Pi.sub_apply,pair_sub_right,sum_sub_distrib]

lemma work_eq (paths : Axis → List (Tap Axis)) (U W : Field M) :
    work paths U W = pairing 1 (fieldResponse paths U) (rawCurl U (spin U W)) :=
  (parts_sum ..).symm

theorem SymmetricForm.work_difference (f : SymmetricForm P 1) (hh : 0 < h)
    (paths : Axis → List (Tap Axis)) (U W : Field M) :
    work paths U W - (flatAction P h W-flatAction P h U) =
      pairing 1 (fieldResponse paths U - P (raw U)) (raw W-raw U)
      - pairing 1 (fieldResponse paths U) (raw W-raw U-rawCurl U (spin U W))
      - form P 1 (raw W-raw U) (raw W-raw U)/2 := by
  have a := f.shift (raw U) (raw W-raw U)
  rw [add_sub_cancel] at a
  have z : pairing 1 (fieldResponse paths U - P (raw U)) (raw W-raw U) =
      pairing 1 (fieldResponse paths U) (raw W-raw U) - form P 1 (raw U) (raw W-raw U) := by
    simp only [form,pairing,Pi.sub_apply,pair_sub_left,sum_sub_distrib]
  rw [work_eq,flat_raw _ hh,flat_raw _ hh,a,z,
    pairing_sub 1 (fieldResponse paths U) (raw W-raw U)]
  ring

#print axioms work_eq
#print axioms SymmetricForm.work_difference

end YMCS.Peak.Lattice
