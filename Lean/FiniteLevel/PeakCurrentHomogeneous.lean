import PeakCurrentScaling
/-!
# The transport model scales exactly under a change of units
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

lemma along_scalar (U : Field M) (r : ℝ) (w : Uniform M) (ω : List (Axis × Bool)) :
    along (direct U) ω (r • w) = r • along (direct U) ω w := by
  induction ω with
  | nil => rfl
  | cons a ω ih =>
    simp only [along,List.foldr_cons] at ih ⊢
    rw [ih]
    split <;> exact map_smul _ _ _

lemma correction_scalar (U : Field M) (r : ℝ) (F : Axis → Uniform M)
    (p : List (Tap Axis)) :
    correction (direct U) (r • F) p = r • correction (direct U) F p := by
  induction p with
  | nil => simp [correction]
  | cons a p ih =>
    change a.weight • (along (direct U) a.path (r • F a.input)-r • F a.input)
      + correction (direct U) (r • F) p =
      r • (a.weight • (along (direct U) a.path (F a.input)-F a.input) + correction (direct U) F p)
    rw [ih,along_scalar,← smul_sub,smul_add,smul_comm a.weight]

lemma lift_scalar (paths : Axis → List (Tap Axis)) (U : Field M) (r : ℝ)
    (F : Axis → Uniform M) : liftKernel paths U (r • F) = r • liftKernel paths U F := by
  funext i
  rw [liftKernel,Pi.smul_apply,Pi.smul_apply,liftKernel,correction_scalar,smul_add]

theorem current_raw (paths : Axis → List (Tap Axis)) (U : Field M)
    (hh : 0 < h) (i : Axis) (x : Site M) :
    current U 1 (liftKernel paths U (raw U)) i x =
      h^3 • current U h (liftKernel paths U (dual U h)) i x := by
  rw [raw_eq U hh,lift_scalar]
  simp only [current,Shift.curl,Shift.D,inv_one,one_smul,Pi.smul_apply,map_smul,← smul_sub]
  rw [smul_smul,show h^3*h⁻¹ = h^2 by field_simp]

#print axioms lift_scalar
#print axioms current_raw

end YMCS.Peak.Lattice
