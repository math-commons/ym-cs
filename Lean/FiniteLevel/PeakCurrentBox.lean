import PeakCurrentIntegrate
/-!
# Enlarging a localized edit by a single layer of sites
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}

theorem Edit.covers (z : Edit o h L b c U W) (hh : 0 < h) :
    CoversFaces (zone (radius h o) (L+h)) U W := by
  intro x hx i
  have e : L+h < radius h o x :=
    lt_of_not_ge (fun a => hx (mem_filter.mpr ⟨mem_univ _,a⟩))
  exact ⟨z.off x i (by linarith),fun j => z.off _ i (by
    linarith only [e,(abs_le.mp ((radius_radial hh o).step x j)).1])⟩

lemma link_chart (link : LinkCap U h b) (cap : Cap U h) (hh : 0 < h)
    (a₀ : 1 ≤ m) (b₀ : b ≤ m) : Chart U (m*h) := by
  refine ⟨fun e => (link e.1 e.2).trans (mul_le_mul_of_nonneg_right b₀ hh.le),?_⟩
  exact fun x i j => (cap x i j).trans
    (pow_le_pow_left₀ hh.le (le_mul_of_one_le_left hh.le a₀) _)

lemma blank_chart (M : Shape) (r : ℝ) (hr : 0 ≤ r) : Chart (1 : Field M) r := by
  constructor
  · intro e
    simpa only [Pi.one_apply,op.zero] using hr
  intro x i j
  simpa [Torus.face,op.zero] using sq_nonneg r

theorem Edit.chart (z : Edit o h L b c U W) (hh : 0 < h)
    (b₀ : b ≤ m) (c₀ : c ≤ m^2) : Chart W (m*h) := by
  refine ⟨fun e => (z.links e.1 e.2).trans (mul_le_mul_of_nonneg_right b₀ hh.le),?_⟩
  intro x i j
  rw [mul_pow]
  exact (z.faces x i j).trans (mul_le_mul_of_nonneg_right c₀ (sq_nonneg _))

#print axioms Edit.covers
#print axioms link_chart
#print axioms Edit.chart

end YMCS.Peak.Lattice
