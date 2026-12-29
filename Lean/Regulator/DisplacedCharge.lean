import DisplacedSlice
import QuadraticFrames

open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum.Slice
open Prediction Cells Schur.Estimate LatticePaths
open scoped Classical
noncomputable section
variable (l : ℕ+) (M : Shape)

abbrev Space2 := PiLp 2 (fun _ : Free l M => Colour.Triple)

def change (g : Frames M) : Space2 l M ≃ₗᵢ[ℝ] Space2 l M :=
  LinearIsometryEquiv.piLpCongrRight 2 (high l M g)
/-- Chapter 3 uses the output coupling. Thus t is the inverse
square root of the output coupling, and the potential carries l. -/
def bare (τ : ℝ) (F : Field (fine l M) → ℝ)
    (V : Field M) (U : Field (fine l M)) (X : Space2 l M) :=
  l.val * F (displace l M U X.ofLp) + distance l M (displace l M U X.ofLp) V / τ

lemma units (τ : ℝ) (F : Field (fine l M) → ℝ)
    (V : Field M) (U : Field (fine l M)) (X : Space2 l M) :
    bare l M τ F V U X =
    charge l M l.val τ (fun z => l.val * F z) V (displace l M U X.ofLp) := by
  rw [bare,charge,div_self (by positivity : (l.val:ℝ) ≠ 0),one_div,div_eq_mul_inv,mul_comm τ⁻¹]

lemma equal_distance (g : Frames M) (V : Field M) (U : Field (fine l M)) :
    distance l M (rotate (expand l M g) U) (rotate g V) = distance l M U V := by
  have e (a b v u : SU) :
      a * v * b⁻¹ * (a * u * b⁻¹)⁻¹ = a * (v * u⁻¹) * a⁻¹ := by group
  simp only [distance,lag,covariance,corners_expand,rotate,e,defect_frame]

variable {l M} {τ : ℝ} {F : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)} {g : Frames M}

def Previous (F : Field (fine l M) → ℝ) (U : Field (fine l M)) (g : Frames M) :=
  ∀ᶠ X : Space2 l M in 𝓝 0, F (rotate (expand l M g) (displace l M U X.ofLp)) =
    F (displace l M U X.ofLp)

theorem cost_pair (a : Previous F U g) :
    ∀ᶠ X in 𝓝 0,
      bare l M τ F (rotate g V) (rotate (expand l M g) U) (change l M g X) =
        bare l M τ F V U X := by
  filter_upwards [a] with X hx
  have z : (change l M g X).ofLp = fun i => high l M g i (X i) := rfl
  rw [bare,bare,z,raw,equal_distance,hx]

theorem wilson (β : ℝ) (U : Field (fine l M)) (g : Frames M) :
    Previous (fun z => β * energy z) U g := by
  exact Eventually.of_forall fun _ => congrArg (β * ·) (energy_rotated _ _)

end
end YMCS.Torus.Vacuum.Slice
