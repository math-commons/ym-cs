import PeakCurrentDual
/-!
# Backward curl has the negative sign for the cyclic variation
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

lemma cyclic_parts (T : Axis → Axis → Axis → ℝ) :
    (∑ i, (T i (i+1) (i+2) - T i (i+2) (i+1))) =
    -(∑ i, (T (i+2) (i+1) i - T (i+1) (i+2) i)) := by
  simp only [Fin.sum_univ_three]
  change T 0 1 2 - T 0 2 1 + (T 1 2 0 - T 1 0 2) + (T 2 0 1 - T 2 1 0) =
    -(T 2 1 0 - T 1 2 0 + (T 0 2 1 - T 2 0 1) + (T 1 0 2 - T 0 1 2))
  ring

theorem parts (U : Field M) (h : ℝ) (F E : Axis → Uniform M) :
    pairing h F (rawCurl U E) = -pairing h (current U 1 F) E := by
  have e (i : Axis) : current U 1 F i = Shift.curl 1 (backwards (direct U)) F (i+1) (i+2) := rfl
  simp only [pairing,e,rawCurl,Shift.curl,backwards,pair_sub_left,pair_sub_right,raw_adjoint]
  exact cyclic_parts (fun i j k => pair h (Shift.D 1 (direct U j).symm (F i)) (E k))

theorem parts_sum (U : Field M) (F E : Axis → Uniform M) :
    pairing 1 F (rawCurl U E) = -(∑ i, ∑ x, ⟪current U 1 F i x,E i x⟫) := by
  rw [parts,pairing_sum zero_lt_one,one_pow,one_mul]

#print axioms parts
#print axioms parts_sum

end YMCS.Peak.Lattice
