import PeakLocalForce
/-!
# Translation estimates by parallel transport along a positive word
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

def offset (M : Shape) : List Axis → Site M
  | [] => 0
  | i :: z => Prediction.d M i + offset M z

def walk (U : Field M) (v : Sections M) : List Axis → Sections M
  | [] => v
  | i :: z => transport U i (walk U v z)

lemma endpoint (U : Field M) (v : Sections M) (x : Site M) (ω : List Axis) :
    ‖walk U v ω x‖ = ‖v (x + offset M ω)‖ := by
  induction ω generalizing x with
  | nil => simp [walk,offset]
  | cons i z ih =>
    rw [walk,transport_at,LinearIsometryEquiv.norm_map,ih,offset,← add_assoc]
    rfl

lemma Radial.end_le (f : Radial ρ h) (x : Site M) (ω : List Axis) :
    ρ (x + offset M ω) ≤ ρ x + ω.length * h := by
  induction ω generalizing x with
  | nil => simp [offset]
  | cons i z ih =>
    rw [offset,← add_assoc,List.length_cons]
    push_cast
    have a := f.forward_le (le_refl (ρ x)) i
    change ρ (x + Prediction.d M i) ≤ _ at a
    linarith only [a, ih (x + Prediction.d M i)]

theorem walk_le (U : Field M) (hh : 0 < h) (V : Axis → Sections M)
    (i : Axis) (ω : List Axis) :
    ‖walk U (V i) ω - V i‖ ≤ ω.length*h*√(full h (transport U) V) := by
  induction ω with
  | nil => simp [walk]
  | cons j z ih =>
    rw [walk,List.length_cons]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (transport U j (V i)) _).trans ?_
    rw [← map_sub,LinearIsometryEquiv.norm_map,increment hh]
    push_cast
    exact (add_le_add ih (mul_le_mul_of_nonneg_left (part_le h (transport U) V j i)
      hh.le)).trans_eq (by ring)

#print axioms endpoint
#print axioms Radial.end_le
#print axioms walk_le

end YMCS.Peak.Lattice
