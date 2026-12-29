import CalibratedFixed
import CutScore

/-!
# Combining an integrated estimate off a trial space with its compression and residual
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

open scoped InnerProductSpace ComplexConjugate
open Strip.Cutoff
variable {α₀ w₀ : ℕ → ℝ} {m : ℕ} {H : Strip.Cutoff.Panel}

open Integrated
variable {ι D : Type} [Fintype ι] [AddCommGroup D] [Module ℂ D]
  {A : Slab.V H →ₗ[ℂ] D} {p : ι → ℝ} {G W : ι → Slab.V H → Slab.V H}
  {δ η h b₀ : ℝ}

def TrialBlock (H : Strip.Cutoff.Panel) (m : ℕ) (A : Slab.V H →ₗ[ℂ] D) (h b₀ : ℝ) :=
  ∀ f : Slab.V H, ∃ y z : Slab.V H, y+z=f ∧ A z = 0 ∧ ⟪y,z⟫_ℂ=0 ∧
    (⟪y,tick H m y⟫_ℂ).re ≤ h*‖y‖^2 ∧ (⟪y,tick H m z⟫_ℂ).re ≤ b₀*‖y‖*‖z‖

theorem TrialBlock.bound (t : TrialBlock H m A h b₀) (s : Restricted (tick H m) A a)
    (x : h ≤ B) (y : a ≤ B) (r : b₀^2 ≤ (B-h)*(B-a)) : FormBound H m B := by
  intro f
  obtain ⟨v,w,e,i,j,k,l⟩ := t f
  have z := s w i
  have b := (target_iff ..).mpr ⟨x,y,r⟩
  have u := (two_forms h a b₀ ‖v‖ ‖w‖).trans (mul_le_mul_of_nonneg_right b (by positivity))
  rw [← e,sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ j,← sq,← sq,
    map_add,inner_add_left,inner_add_right,inner_add_right,
    Complex.add_re,Complex.add_re,Complex.add_re,symmetric_real (tick_sym H m) w v]
  linarith only [k,l,u,z]

theorem integrated_form (t : TrialBlock H m A h b₀)
    (s : LocalCost p G (tick H m) W a b) (c : Comparison p G A δ η)
    (x : h ≤ B) (y : a+b*(1-δ*(1-2*η)) ≤ B)
    (r : b₀^2 ≤ (B-h)*(B-(a+b*(1-δ*(1-2*η))))) : FormBound H m B :=
  t.bound (s.restrict c) x y r

theorem integrated_direct (s : LocalCost p G (tick H m) W a b)
    (c : Comparison p G (0 : Slab.V H →ₗ[ℂ] Slab.V H) δ η)
    (y : a+b*(1-δ*(1-2*η)) ≤ B) : FormBound H m B :=
  fun f => (s.restrict c f rfl).trans (mul_le_mul_of_nonneg_right y (sq_nonneg _))

#print axioms TrialBlock.bound
#print axioms integrated_form
#print axioms integrated_direct

end YMCS.Five.Exterior.Slab.AlongTime
