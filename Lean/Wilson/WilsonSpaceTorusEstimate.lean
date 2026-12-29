import WilsonSpaceTorusBasis
/-!
# The same spatial price works throughout every interior lag sequence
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


variable {W : ℕ → ℕ → ℝ → ℂ}

variable (d : BasisData N b k L θ W)
    {f g : Window}


theorem Aperture.amount (u : Aperture N b k L θ) (p q : ℕ)
    (a : Near (span N) atTop x t) (w : t ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ i in atTop, ∀ v z, ‖plate N b k L p q i (x i) v z‖ ≤ modulus θ (pad t) + 1 := by
  have j : Palette N b k L (fun _ _ _ => 0) θ := ⟨u,fun _ => by simp⟩
  apply all_positions
  intro v z
  filter_upwards [(j.pair p q v z).bound 0 2 a w] with i c
  exact (norm_sub_le _ _).trans (add_le_add c norm_one.le)

theorem Aperture.price (u : Aperture N b k L θ) (p q : ℕ)
    (a : Near (span N) atTop x t) (w : t ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ i in atTop, ∀ f g v z : Window,
      dist (tested N b k L p q f g i (x i)) (tested N b k L p q v z i (x i)) ≤
        (dist f v + dist g z) * (modulus θ (pad t)+1) := by
  filter_upwards [u.amount p q a w] with i h
  intro f g v z
  rw [dist_eq_norm,tested,tested,add_sub_add_left_eq_sub]
  exact sample_estimate h ((norm_nonneg _).trans (h 0 0)) f g v z

theorem approximate_pair (f g : Window) {M ε : ℝ} (p : 0 < M) (e : 0 < ε) :
    ∃ r s, (dist f (windows r) + dist g (windows s)) * M < ε := by
  have d : 0 < ε/M/2 := by positivity
  obtain ⟨r,h⟩ := dense_windows f d
  obtain ⟨s,u⟩ := dense_windows g d
  exact ⟨r,s,(lt_div_iff₀ p).mp ((add_lt_add h u).trans_eq (add_halves _))⟩

#print axioms Aperture.amount
#print axioms Aperture.price
#print axioms approximate_pair
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
