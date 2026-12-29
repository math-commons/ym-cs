import PeakLocalGrowth
/-!
# Cost in physical units at a fixed number of annuli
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

def budgetAt (m p h R c : ℝ) (N : ℕ) (d₀ : ℝ) :=
  ((22+18*m)*p^2+5220*h^2)*(6*geo R N)^3 + (108+72*m)*(648*c/N) + 2*d₀

lemma upper_scale (m p h w e δ : ℝ) :
    h^3*upper m p h w e δ = upper m p h (h^3*w) (h^3*e) (h^3*δ) := by
  unfold upper
  ring

theorem Quad.price_bound (g : Quad (radius h o) h R (3*geo R N) (4*c) F)
    (hh : 0 < h) (hr : h ≤ R) (hn : 0 < N) (hm : 0 ≤ m) (p δ : ℝ) :
    let χ := shade (radius h o) R N
    h^3*upper m p h (weight χ) (loss χ h F) δ ≤ budgetAt m p h R c N (h^3*δ) := by
  intro χ
  have a := shade_weight o hh hr hn
  have b := g.boundary hh hr hn (radius_radial hh o)
  have b₀ : h^3 * loss χ h F ≤ 648*c/N := b.trans_eq (by ring)
  rw [upper_scale]
  unfold upper budgetAt
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left a (by positivity))
    (mul_le_mul_of_nonneg_left b₀ (by positivity))) le_rfl

def probe (o : Site M) (h R : ℝ) (N : ℕ) (F : Axis → Uniform M) :=
  band (shade (radius h o) R N) F

def Stable (U : Field M) (h m δ : ℝ) (V : Axis → Sections M) :=
  -δ ≤ m * exterior h (transport U) V + sineTerm U h V

#print axioms Quad.price_bound

end YMCS.Peak.Lattice
