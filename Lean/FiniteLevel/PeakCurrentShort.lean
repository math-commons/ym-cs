import PeakCurrentSupport
/-!
# Two summable errors for a short simultaneous increment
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

structure Short (T : Finset (Site M)) (U W : Field M) (r a : ℝ) : Prop where
  chart : Chart U (20*r)
  cover : CoversFaces T U W
  moved : Moved U W (8*a*r)
  speed : ∀ i x, ‖(raw W-raw U) i x‖ ≤ 2000*a*r^2
  pos : 0 ≤ a
  low : a ≤ r^3

lemma Short.raw_cost (p : Short T U W r a) (i : Axis) :
    oneMass 1 ((raw W-raw U) i) ≤ T.card*(2000*a*r^2) :=
  bound_support T (p.speed i) (fun x hx => p.cover.raw_off x hx i)

theorem Short.linear_cost (p : Short T U W r a) (hr : 0 < r) (sm : r ≤ 1)
    (i : Axis) :
    oneMass 1 ((raw W-raw U-rawCurl U (spin U W)) i) ≤ T.card*(14000*a*r^3) := by
  refine bound_support T (fun x => (p.moved.increment p.chart.cap i x).trans ?_) ?_
  · have d : a ≤ r := p.low.trans (pow_le_of_le_one hr.le sm (by decide))
    have y := p.pos
    linarith only [mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ a*r^2),
      show 0 ≤ a*r^3 by positivity]
  intro x hx
  rw [Pi.sub_apply,Pi.sub_apply,p.cover.raw_off x hx i,p.cover.curl_off x hx i,sub_zero]

theorem Short.sup (p : Short T U W r a) (hr : 0 < r) (sm : r ≤ 1) (i : Axis) :
    ‖(raw W - raw U) i‖ ≤ 2000*r^3 := by
  have d : a ≤ r := p.low.trans (pow_le_of_le_one hr.le sm (by decide))
  exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun x =>
    (p.speed i x).trans (by linarith only [mul_le_mul_of_nonneg_right d (sq_nonneg r)]))

#print axioms Short.raw_cost
#print axioms Short.linear_cost
#print axioms Short.sup

end YMCS.Peak.Lattice
