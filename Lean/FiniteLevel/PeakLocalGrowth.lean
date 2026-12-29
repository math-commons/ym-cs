import PeakLocalWeight
/-!
# The raw quadratic estimate suffices for the smoothed trial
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

theorem Width.growth (w : Width U h t n) (hh : 0 < h) (ht : 0 < t)
    (hr : 14*t ≤ R) (hc : 0 ≤ c) (f : Radial ρ h)
    (g : Quad ρ h R (4*geo R N) c (dual U h)) :
    Quad ρ h R (3*geo R N) (4*c) (trial U h n) := by
  intro i z lo hi
  have rp : 0 < R := by linarith
  have b := g i (z+14*t) (by linarith only [lo,ht])
    (by linarith only [geo_le rp N,hi,hr])
  have a := w.mass_le hh f z i
  refine (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ h^3)).trans (b.trans ?_)
  have e : (z+14*t)^2 ≤ (2*z)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith only [lo,hr]) _
  exact (mul_le_mul_of_nonneg_left e hc).trans_eq (by ring)

theorem Quad.thin (g : Quad ρ h R (3*geo R N) (4*c) F)
    (hc : 0 ≤ c) (hs : 0 < s) (high : s ≤ R) (large : 55296*c ≤ R) (i : Axis) :
    16*(h^3 * mass ρ (s+R) (F i)) ≤ (R/6)^3 := by
  have a := geo_le (hs.trans_le high) N
  have b := g i (s+R) (by linarith) (by linarith)
  have e : (s+R)^2 ≤ (2*R)^2 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have d := mul_le_mul_of_nonneg_left e (show 0 ≤ 4*c by positivity)
  linarith only [b,d,mul_le_mul_of_nonneg_right large (sq_nonneg R)]

#print axioms Width.growth
#print axioms Quad.thin

end YMCS.Peak.Lattice
