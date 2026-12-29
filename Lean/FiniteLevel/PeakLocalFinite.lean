import PeakLocalObstacle
/-!
# Finite lattice contradiction test using only the raw field, the local force and one probe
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
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}

theorem Cap.obstruction (u : Cap U h) (a : Scales h t s R c N)
    (small : t ≤ 1) (low : h ≤ t^3) (wide : Wide M h R)
    (hm : 0 ≤ m) (hq : 0 ≤ q) (hl : 0 ≤ l)
    (g : Quad (radius h o) h R (4*geo R N) c (dual U h)) :
    ∃ n, Width U h t n ∧ ∀ W : Axis → Uniform M,
      Spread (direct U) (dual U h) W q → (∀ i, ‖W i‖ ≤ l) →
      ∀ (b δ : ℝ) (i : Axis), 0 ≤ b →
      Force U h W (radius h o) (2*geo R N+16*t) b →
      PeakOn (zone (radius h o) s) (trial U h n i) →
      Stable U h m δ (probe o h R N (trial U h n)) →
      (s/6)^3 ≤ 16*R^2 * budgetAt m (price h t q l b) h R c N (h^3*δ) := by
  obtain ⟨n,w,res⟩ := u.averaged a.mesh a.width small low hq hl
  refine ⟨n,w,?_⟩
  intro W row size b δ i hb force keep test
  have r : 0 < R := by linarith only [a.mesh,a.low,a.high]
  have e := w.equations a.mesh a.width hq hl hb (radius_radial a.mesh o)
    (res W row size) force (shade_in _ r N)
  exact w.obstacle a u wide hm g keep e test

#print axioms Cap.obstruction

end YMCS.Peak.Lattice
