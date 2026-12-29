import PeakCurrentError
/-!
# Fifth order action discrepancy for a subinterval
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

def workCost (K : ℝ) :=
  3*(2*K*20^3)*2000 + 3*(20^2*(1+2*K))*14000 + 3*(1+2*K)*2000^2/2

lemma workCost_nonneg (hk : 0 ≤ K) : 0 ≤ workCost K := by unfold workCost; positivity

theorem Short.pay (z : Short T U W r a) (hr : 0 < r) (sm : r ≤ 1) (hh : 0 < h)
    (hk : 0 ≤ K) (p : Matched P paths K) (f : SymmetricForm P h) :
    work paths U W - (flatAction P h W-flatAction P h U) ≤ workCost K * r^5 * T.card * a := by
  let F := fieldResponse paths U
  let D := raw W - raw U
  have b₀ : ∀ i, ‖(F-P (raw U)) i‖ ≤ 2*K*(20*r)^3 :=
    p.response_error z.chart (by positivity)
  have b₁ : ∀ i, ‖F i‖ ≤ (20*r)^2*(1+2*K) := p.response_size z.chart (by positivity)
  have b₂ : ∀ i, ‖P D i‖ ≤ (1+2*K)*(2000*r^3) :=
    fun i => (p.coefficients zero_lt_one i).sup_bound (z.sup hr sm)
  have e := (abs_le.mp (pairing_bound zero_lt_one (by positivity) b₀ z.raw_cost)).2
  have v := (abs_le.mp (pairing_bound zero_lt_one (by positivity) b₁ (z.linear_cost hr sm))).1
  have w := (abs_le.mp (pairing_bound zero_lt_one (by positivity) b₂ z.raw_cost)).1
  rw [(f.unscale hh).work_difference hh]
  unfold form workCost
  dsimp only [F,D] at e v w
  linarith only [e,v,w]

#print axioms workCost_nonneg
#print axioms Short.pay

end YMCS.Peak.Lattice
