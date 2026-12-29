import PeakLocalCost
/-!
# The finite numerical obstruction for a single trial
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

structure Scales (h t s R c : ℝ) (N : ℕ) : Prop where
  mesh : 0 < h
  width : 0 < t
  low : 6*h ≤ s
  high : s ≤ R
  margin : 14*t ≤ R
  cost : 0 ≤ c
  large : 55296*c ≤ R
  count : 0 < N

theorem Width.obstacle (w : Width U h t n) (a : Scales h t s R c N) (u : Cap U h)
    (wide : Wide M h R) (hm : 0 ≤ m)
    (g : Quad (radius h o) h R (4*geo R N) c (dual U h))
    (keep : PeakOn (zone (radius h o) s) (trial U h n i))
    (eqs : LocalEqs U h (trial U h n) (shade (radius h o) R N) p)
    (test : Stable U h m δ (probe o h R N (trial U h n))) :
    (s/6)^3 ≤ 16*R^2 * budgetAt m p h R c N (h^3*δ) := by
  have f := radius_radial a.mesh o
  have hs : 0 < s := by linarith only [a.mesh,a.low]
  have hr := hs.trans_le a.high
  have h₀ : h ≤ R := by linarith only [a.mesh,a.low,a.high]
  have b := w.growth a.mesh a.width a.margin a.cost f g
  have r := f.necessary (radius_base h o) u a.mesh a.low a.high wide
    (shade_small _ _ a.count) (fun _ e => shade_one hr a.count (e.trans a.high))
    keep (b.thin a.cost hs a.high a.large i) hm w.size eqs (δ:=δ) test
  exact r.trans (mul_le_mul_of_nonneg_left (b.price_bound a.mesh h₀ a.count hm p δ)
    (by positivity))

#print axioms Width.obstacle

end YMCS.Peak.Lattice
