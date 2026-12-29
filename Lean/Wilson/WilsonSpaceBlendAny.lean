import WilsonSpaceBlendData
/-!
# Uniform all-anchor bounds from arbitrary adapted anchor sequences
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


theorem all_positions {P : ∀ i, Plane.Base (N i) → Plane.Base (N i) → Prop}
    (e : ∀ v w : ∀ i, Plane.Base (N i), ∀ᶠ i in atTop, P i (v i) (w i)) :
    ∀ᶠ i in atTop, ∀ v w, P i v w := by
  let Q (i : ℕ) (x : Plane.Base (N i) × Plane.Base (N i)) := ¬P i x.1 x.2
  let bad (i : ℕ) := Classical.epsilon (Q i)
  filter_upwards [e (fun i => (bad i).1) (fun i => (bad i).2)] with i y
  intro v w
  by_contra u
  have l : ∃ x, Q i x := ⟨(v,w),u⟩
  exact Classical.epsilon_spec l y

include h

theorem Palette.bound (a : Near (span N) atTop x t) (u : t ∈ Set.Ioo (0:ℝ) 1) :
    ∀ᶠ i in atTop, ‖ink N b k L F p q i (x i)‖ ≤ modulus θ (pad t) + 2 := by
  have g : ∀ᶠ i in atTop, ∀ v w,
      ‖plate N b k L p q i (x i) v w‖ ≤ modulus θ (pad t) + 1 := by
    apply all_positions
    intro v w
    filter_upwards [(h.pair p q v w).bound 0 2 a u] with i r
    exact (norm_sub_le _ _).trans (add_le_add r (norm_one.le))
  filter_upwards [h.prices p,h.prices q,g] with i v w j
  rw [ink]
  have r := modulus_pos (θ:=θ) (padding u).1
  refine (norm_add_le _ _).trans ((add_le_add norm_one.le
    (stencil_unit v w (by positivity) j)).trans_eq ?_)
  ring

#print axioms all_positions
#print axioms Palette.bound
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
