import PeakLocalFinite
/-!
# One small parameter dominates the three physical errors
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

def ceilingCost (m q l R c : ℝ) (N : ℕ) (t : ℝ) :=
  16*R^2 * budgetAt m (price t t q l t) t R c N t

theorem cost_mono (hm : 0 ≤ m) (hq : 0 ≤ q) (hl : 0 ≤ l)
    (hr : 0 < R) (hh : 0 < h) (h₀ : h ≤ t) (hb : 0 ≤ b) (b₀ : b ≤ t)
    (e : h^3*δ ≤ t) (N : ℕ) (c : ℝ) :
    16*R^2 * budgetAt m (price h t q l b) h R c N (h^3*δ) ≤
      ceilingCost m q l R c N t := by
  have ht := hh.trans_le h₀
  have v := geo_pos hr N
  have pp : 0 ≤ price h t q l b := by unfold price; positivity
  have pe : price h t q l b ≤ price t t q l t := by unfold price; gcongr
  unfold ceilingCost budgetAt
  gcongr

theorem cost_cont (m q l R c : ℝ) (N : ℕ) :
    Continuous (ceilingCost m q l R c N) := by
  unfold ceilingCost budgetAt price
  fun_prop

#print axioms cost_mono
#print axioms cost_cont

end YMCS.Peak.Lattice
