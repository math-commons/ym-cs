import PeakLocalSpeed
/-!
# Local sup norm and local square-sum norm on a radial sublevel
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

def inside (ρ : Site M → ℝ) (R : ℝ) : Uniform M →ₗ[ℝ] Uniform M where
  toFun v x := if ρ x ≤ R then v x else 0
  map_add' v w := by ext x; by_cases e : ρ x ≤ R <;> simp [e]
  map_smul' c v := by ext x; by_cases e : ρ x ≤ R <;> simp [e]

lemma inside_at (ρ : Site M → ℝ) (R : ℝ) (v : Uniform M) (x : Site M) :
    inside ρ R v x = if ρ x ≤ R then v x else 0 := rfl

def fieldSup (ρ : Site M → ℝ) (R : ℝ) (v : Uniform M) := ‖inside ρ R v‖

lemma fieldSup_of (hx : ρ x ≤ R) (v : Uniform M) : ‖v x‖ ≤ fieldSup ρ R v := by
  simpa only [fieldSup,inside_at,if_pos hx] using norm_le_pi_norm (inside ρ R v) x

lemma fieldSup_le (hb : 0 ≤ b) (f : ∀ x, ρ x ≤ R → ‖v₀ x‖ ≤ b) :
    fieldSup ρ R v₀ ≤ b := by
  refine (pi_norm_le_iff_of_nonneg hb).mpr fun x => ?_
  rw [inside_at]
  split
  · exact f x ‹_›
  · simpa using hb

lemma Radial.forward_le (f : Radial ρ h) (hx : ρ x ≤ R) (i : Axis) :
    ρ (Torus.step x i) ≤ R+h := by
  linarith only [hx,(abs_le.mp (f.step x i)).2]

lemma Radial.backward_le (f : Radial ρ h) (hx : ρ x ≤ R) (i : Axis) :
    ρ (prior x i) ≤ R+h := by
  have z := (abs_le.mp (f.step (prior x i) i)).1
  rw [show Torus.step (prior x i) i = x from sub_add_cancel x (Prediction.d M i)] at z
  linarith only [hx,z]

lemma avg_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : Uniform M →ₗ[ℝ] E) (hn : 0 < n) (g : ℕ → Uniform M)
    (a : ∀ k < n, ‖J (g k)‖ ≤ b) :
    ‖J ((n:ℝ)⁻¹ • ∑ k ∈ range n, g k)‖ ≤ b := by
  rw [map_smul,map_sum]
  exact average hn _ a

theorem Radial.sup_budget (f : Radial ρ h) (U : Field M) :
    Budget U h (fieldSup ρ) := by
  constructor
  · intro R L r v
    exact fieldSup_le (norm_nonneg _) fun _ a => fieldSup_of (a.trans r) v
  · intro R i v
    apply fieldSup_le (norm_nonneg _)
    intro x a
    rw [direct_at,LinearIsometryEquiv.norm_map]
    exact fieldSup_of (f.forward_le a i) _
  · exact fun hn R _ g => avg_map (inside ρ R) hn g

#print axioms Radial.sup_budget

end YMCS.Peak.Lattice
