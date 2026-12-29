import PeakLatticeSmoothed
/-!
# Exact forward and backward product rules for a scalar spatial cutoff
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

def cut (χ : Site M → ℝ) (v : Uniform M) : Sections M :=
  WithLp.toLp 2 (fun x => χ x • v x)

def band (χ : Site M → ℝ) (F : Axis → Uniform M) (i : Axis) := cut χ (F i)
def prior (x : Site M) (i : Axis) := x - Prediction.d M i
def plus (χ : Site M → ℝ) (h : ℝ) (x : Site M) (i : Axis) :=
  h⁻¹ * (χ (Torus.step x i) - χ x)
def minus (χ : Site M → ℝ) (h : ℝ) (x : Site M) (i : Axis) :=
  h⁻¹ * (χ (prior x i) - χ x)

lemma cut_at (χ : Site M → ℝ) (v : Uniform M) (x : Site M) :
    cut χ v x = χ x • v x := rfl

theorem forward_rule (U : Field M) (χ : Site M → ℝ) (v : Uniform M)
    (h : ℝ) (x : Site M) (i : Axis) :
    D h (transport U i) (cut χ v) x =
      χ x • D h (direct U i) v x + plus χ h x i • direct U i v x := by
  change h⁻¹ • (transport U i (cut χ v) x - cut χ v x) =
    χ x • h⁻¹ • (direct U i v x - v x) + _ • direct U i v x
  rw [transport_at,cut_at,cut_at,direct_at,map_smul,plus]
  module

lemma back_at (U : Field M) (v : Sections M) (x : Site M) (i : Axis) :
    (transport U i).symm v x =
      (Colour.adjoint (U (prior x i,i))).symm (v (prior x i)) := by
  apply (Colour.adjoint (U (prior x i,i))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have e := congrArg (fun w : Sections M => w (prior x i))
    ((transport U i).apply_symm_apply v)
  change transport U i ((transport U i).symm v) (prior x i) = _ at e
  rw [transport_at,show Torus.step (prior x i) i = x from sub_add_cancel x (Prediction.d M i)] at e
  exact e

theorem back_rule (U : Field M) (χ : Site M → ℝ) (v : Uniform M)
    (h : ℝ) (x : Site M) (i : Axis) :
    D h (transport U i).symm (cut χ v) x =
      χ x • D h (direct U i).symm v x + minus χ h x i • (direct U i).symm v x := by
  change h⁻¹ • ((transport U i).symm (cut χ v) x - cut χ v x) =
    χ x • h⁻¹ • ((direct U i).symm v x - v x) + _ • (direct U i).symm v x
  have e : (direct U i).symm v x =
      (Colour.adjoint (U (prior x i,i))).symm (v (prior x i)) := rfl
  rw [back_at,cut_at,cut_at,e,map_smul,minus]
  module

#print axioms forward_rule
#print axioms back_rule

end YMCS.Peak.Lattice
