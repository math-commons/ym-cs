import PeakFlatShort
/-!
# Control the coarsest comparison by the first-difference cost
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

def First (w : Uniform M) (o : Site M) (h s K : ℝ) :=
  ∀ u r, h ≤ r → r ≤ u → u ≤ s → ∀ y, Hops h (6*r) y →
    h^3 * mass (radius h o) (6*u) (jump y w) ≤ u * (K*r)^2

lemma tent_jump (n : ℕ) (w : Uniform M) (o x : Site M) :
    tentMean n (jump (x-o) w) o = tentMean n w x - tentMean n w o := by
  have e (a b : Site M) : o + a - b + (x-o) = x + a - b := by abel
  simp only [tentMean,jump,e,bary_sub]

theorem First.compare (f : First w o h s K) (hk : 0 ≤ K) (hh : 0 < h)
    (wide : Wide M h s) (hn : 0 < n) (a : n*h ≤ s)
    (hr : h ≤ r) (b₀ : r ≤ n*h) (hit : radius h o x ≤ r)
    (hb : 0 ≤ b) (price₀ : K*r ≤ n*h*b) :
    ‖tentMean n w x - tentMean n w o‖ ≤ b := by
  rw [← tent_jump]
  have hr₀ := hh.le.trans hr
  refine tent_pack hh hn (fun i => a.trans (wide i)) hb
    ((f _ r hr b₀ a _ (short_path hh hit hr)).trans ?_)
  have e := pow_le_pow_left₀ (mul_nonneg hk hr₀) price₀ 2
  exact (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ n*h)).trans_eq (by ring)

#print axioms First.compare

end YMCS.Peak.Lattice
