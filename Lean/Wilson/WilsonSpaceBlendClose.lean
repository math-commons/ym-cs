import WilsonSpaceBlendAny
/-!
# Common lag modulus for arbitrary spatial smearing
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}

variable (h : Palette N b k L F θ) (p q : ℕ)


include h

theorem Palette.close {ε : ℝ} (u : t ∈ Set.Ioo (0:ℝ) 1) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s-t| < δ → ∀ p q : ℕ, ∀ x y : ℕ → ℤ,
      Near (span N) atTop x t → Near (span N) atTop y s →
      ∀ᶠ i in atTop, dist (ink N b k L F p q i (x i)) (ink N b k L F p q i (y i)) < ε := by
  have e' := half_pos e
  obtain ⟨m,g,k₀⟩ := select_m (3*modulus θ (pad t)^2) (sq_pos_of_pos e')
  have d := (padding u).1
  refine ⟨pad t/m/2,by positivity,?_⟩
  intro s z p q x y a b₀
  have r : ∀ᶠ i in atTop, ∀ v w,
      ‖plate N b k L p q i (x i) v w - plate N b k L p q i (y i) v w‖ ≤ ε/2 := by
    apply all_positions
    intro v w
    filter_upwards [(h.pair p q v w).slab 0 2 a b₀ u m g z] with i l
    rw [plate,plate,sub_sub_sub_cancel_right]
    exact (lt_of_pow_lt_pow_left₀ _ e'.le (l.trans_lt k₀)).le
  filter_upwards [h.prices p,h.prices q,r] with i v w l
  rw [dist_eq_norm,ink,ink,add_sub_add_left_eq_sub,stencil_sub]
  exact (stencil_unit v w e'.le l).trans_lt (half_lt_self e)

#print axioms Palette.close
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
