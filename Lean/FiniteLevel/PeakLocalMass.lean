import PeakLocalBall
/-!
# Local square mass grows only by enlarging the radius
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

def restrictL2 (ρ : Site M → ℝ) (R : ℝ) : Uniform M →ₗ[ℝ] Sections M where
  toFun v := WithLp.toLp 2 (inside ρ R v)
  map_add' v w := by rw [map_add]; rfl
  map_smul' c v := by rw [map_smul]; rfl

def fieldL2 (ρ : Site M → ℝ) (R : ℝ) (v : Uniform M) := ‖restrictL2 ρ R v‖
def zone (ρ : Site M → ℝ) (R : ℝ) : Finset (Site M) := univ.filter (fun x => ρ x ≤ R)
def mass (ρ : Site M → ℝ) (R : ℝ) (v : Uniform M) := ∑ x ∈ zone ρ R, ‖v x‖^2

lemma mass_eq (ρ : Site M → ℝ) (R : ℝ) (v : Uniform M) :
    mass ρ R v = fieldL2 ρ R v ^ 2 := by
  rw [mass,zone,sum_filter,fieldL2,PiLp.norm_sq_eq_of_L2]
  refine sum_congr rfl fun x _ => ?_
  change _ = ‖inside ρ R v x‖^2
  rw [inside_at]
  split <;> simp

lemma compare {w : Sections M} (f : ∀ x, ρ x ≤ R → ‖v₀ x‖ ≤ ‖w x‖) :
    fieldL2 ρ R v₀ ≤ ‖w‖ := by
  rw [← one_mul ‖w‖]
  refine sections_le zero_le_one fun x => ?_
  change ‖inside ρ R v₀ x‖ ≤ _
  rw [one_mul,inside_at]
  split
  · exact f x ‹_›
  · simp

theorem Radial.l2_budget (f : Radial ρ h) (U : Field M) :
    Budget U h (fieldL2 ρ) := by
  constructor
  · intro R L r v
    apply compare
    intro x a
    change ‖v x‖ ≤ ‖inside ρ L v x‖
    rw [inside_at,if_pos (a.trans r)]
  · intro R i v
    unfold fieldL2
    rw [← (transport U i).norm_map (restrictL2 ρ (R+h) v)]
    apply compare
    intro x a
    rw [direct_at,transport_at,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    change _ ≤ ‖inside ρ (R+h) v (Torus.step x i)‖
    rw [inside_at,if_pos (f.forward_le a i)]
  · exact fun hn R _ g => avg_map (restrictL2 ρ R) hn g

#print axioms mass_eq
#print axioms Radial.l2_budget

end YMCS.Peak.Lattice
