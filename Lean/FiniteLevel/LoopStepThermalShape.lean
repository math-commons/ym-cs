import LoopStepThermalAhead
/-!
# Converting trial profiles with a common support into relative shape convergence
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Thermal
open YMCS.Marked.FiniteLevel.Depth YMCS.Contour Real
variable {D : YMCS.Marked.FiniteLevel.Depth.Data} {n i j : ℕ} {a : ℕ → ℝ} {C : ℝ}


open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {M : Shape} {I J : Laws M}

def Relative (X Y : Laws M) (δ : ℝ) : Prop :=
  ∃ c : ℂ, ∀ U, ‖X.a U - c * Y.a U‖ ≤ δ * ‖X.a U‖

theorem Relative.charged {δ : ℝ} (h : Relative I J δ) :
    ∃ c : ℂ, ‖asDensity I - c • asDensity J‖ ≤ δ * I.mass := by
  obtain ⟨c,x⟩ := h
  refine ⟨c,?_⟩
  rw [← scaled_density,← sub_density,density_mass,Laws.mass,Laws.mass,← integral_const_mul]
  exact integral_mono (Laws.ia _).norm (I.ia.norm.const_mul _) x

theorem relative_ratio {δ m : ℝ} {v w : ℂ}
    (v₀ : v ≠ 0) (p : 0 ≤ δ)
    (h : ∀ U, I.a U ≠ 0 → m ≤ ‖I.a U / v‖)
    (e : ∀ U, I.a U = 0 → J.a U = 0)
    (b : ∀ U, ‖I.a U / v - J.a U / w‖ ≤ δ * m) :
    Relative I J δ := by
  refine ⟨v/w,fun U => ?_⟩
  by_cases z : I.a U = 0
  · simp [z,e U z]
  have r := (b U).trans (mul_le_mul_of_nonneg_left (h U z) p)
  have c : I.a U - v/w*J.a U = v * (I.a U/v - J.a U/w) := by
    rw [mul_sub,mul_div_cancel₀ _ v₀]
    ring
  have y : ‖v‖ * ‖I.a U / v‖ = ‖I.a U‖ := by
    rw [← norm_mul,mul_div_cancel₀ _ v₀]
  rw [c,norm_mul]
  refine (mul_le_mul_of_nonneg_left r (norm_nonneg v)).trans_eq ?_
  rw [mul_left_comm,y]

def Coherent (X : ℕ → Laws M) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ d : ℕ, ∀ i j, d ≤ i → d ≤ j → Relative (X i) (X j) δ

theorem coherent {X : ℕ → Laws M} {v : ℕ → ℂ} {m : ℝ} (y : 0 < m)
    (a : ∀ i, v i ≠ 0)
    (l : ∀ i U, (X i).a U ≠ 0 → m ≤ ‖(X i).a U / v i‖)
    (r : ∀ i j U, (X i).a U = 0 → (X j).a U = 0)
    (b : ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, ∀ i j, d ≤ i → d ≤ j →
      ∀ U, ‖(X i).a U / v i - (X j).a U / v j‖ ≤ ε) :
    Coherent X := by
  intro δ p
  obtain ⟨d,e⟩ := b _ (mul_pos p y)
  exact ⟨d,fun i j f g => relative_ratio (a i) p.le (l i) (r i j) (e i j f g)⟩

end Thermal

end Step

#print axioms Step.Thermal.Relative.charged
#print axioms Step.Thermal.relative_ratio
#print axioms Step.Thermal.coherent

end YMCS.Torus.WilsonLoop.Time
