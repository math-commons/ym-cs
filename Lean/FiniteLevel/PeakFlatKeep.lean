import PeakFlatFrame
/-!
# A local oscillation bound survives covariant smoothing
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
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]

theorem Width.near (z : Width U h t n) (hh : 0 < h) (hg : 0 ≤ G)
    (f : LinkCap U h G) (hb : 0 ≤ b) (y : Colour.Triple) (a : ‖y‖ ≤ 1)
    (osc : ∀ x, radius h o x ≤ r+14*t → ‖w x-y‖ ≤ b) (hx : radius h o x ≤ r)
    (i : Axis) :
    let B := box (direct U) n
    ‖direct U i (B (B w)) x-y‖ ≤ b+28*G*t := by
  intro B
  let v := paint M y
  let ρ := radius h o
  have p : fieldSup ρ (r+14*t) (w-v) ≤ b := fieldSup_le hb osc
  have g := (radius_radial hh o).sup_budget U
  have e : fieldSup ρ r (direct U i (B (B (w-v)))) ≤ b := by
    refine (g.move _ _ _).trans ((g.box_le hh z.pos _ _).trans
      ((g.box_le hh z.pos _ _).trans ((g.enlarge ?_ _).trans p)))
    linarith only [z.high,z.h_le hh]
  have d := (fieldSup_of hx _).trans e
  rw [map_sub,map_sub,map_sub,Pi.sub_apply] at d
  have u := (norm_le_pi_norm _ x).trans (f.constant hh hg z y a i)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (direct U i (B (B v)) x) _).trans
    (add_le_add d u)

theorem Width.kept (z : Width U h t n) (hh : 0 < h) (hg : 0 ≤ G)
    (u : Cap U h) (f : LinkCap U h G) (peak : 3/4 ≤ ‖dual U h i o‖)
    (drift : 28*G*t ≤ 1/8)
    (osc : ∀ x, radius h o x ≤ r+14*t → ‖dual U h i x-dual U h i o‖ ≤ 1/8) :
    PeakOn (zone (radius h o) r) (trial U h n i) := by
  intro x hx
  have a := (norm_le_pi_norm (dual U h i) o).trans (u.dual_le hh i)
  have e : ‖trial U h n i x - dual U h i o‖ ≤ 1/8+28*G*t :=
    z.near hh hg f (by norm_num) _ a osc (mem_filter.mp hx).2 i
  linarith only [peak,drift,e,(abs_le.mp
    (abs_norm_sub_norm_le (trial U h n i x) (dual U h i o))).1]

#print axioms Width.near
#print axioms Width.kept

end YMCS.Peak.Lattice
