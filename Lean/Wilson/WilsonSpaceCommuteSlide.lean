import WilsonSpaceCommuteWeak
/-!
# Sliding a real thermal lag implies the corresponding weak imaginary-time identity
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)

open scoped ENNReal
variable {s t θ : ℝ} {p q : ℕ}

variable {A : E ≃ₗᵢ[ℂ] E}


def Hankel (φ : Point → E) (A : E ≃ₗᵢ[ℂ] E) :=
  ∀ p q : ℕ, ∀ s t c d : Date, s.val + t.val = c.val + d.val →
    ⟪packet φ p s.val,A (packet φ q t.val)⟫_ℂ = ⟪packet φ p c.val,A (packet φ q d.val)⟫_ℂ

lemma position_add (s y : ℝ) : position (s+2*y) = position s + (y:ℂ) := by
  rw [position,position,← Complex.ofReal_add]
  congr 1
  ring

include u in
theorem slide (a : Hankel φ A) (s t : Date) (p q : ℕ) :
    Set.EqOn
      (fun z => ⟪packet φ p s.val,A (state φ q (position t.val + z))⟫_ℂ)
      (fun z => ⟪state φ p (position s.val + conj z),A (packet φ q t.val)⟫_ℂ)
      (tube s t) := by
  apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (second_analytic u s t q _) (first_analytic u s t p _) (tube_connected s t) (tube_zero s t)
  apply straight_re.frequently
  apply Eventually.frequently
  filter_upwards [straight_re.eventually
    (mem_nhdsWithin_of_mem_nhds ((tube_open _ _).mem_nhds (tube_zero s t)))] with y h
  obtain ⟨z,w⟩ := tube_real s t h
  rw [Complex.ofReal_re] at z w
  rw [Complex.conj_ofReal,← position_add,← position_add]
  exact a p q s ⟨t.val+2*y,w⟩ ⟨s.val+2*y,z⟩ t (by dsimp;ring)

#print axioms Hankel
#print axioms position_add
#print axioms slide
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
