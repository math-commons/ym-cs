import PeakAngleAlong
/-!
# The cost of replacing a transported plaquette by the angular curl is fourth order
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
open Filter
open scoped Topology

variable {γ : Frames M} {e : Site M × Axis} {P₀ : List (Axis × Bool)}
variable {v₀ w₀ : Lattice.Uniform M}
open YMCS.Ward.Path
variable {c₀ : ℝ}
lemma cost_fourth (r : ℝ) (hd : 0 ≤ d) :
    58*(allowance (d+2) r)^2 + d*(2*allowance (d+2) r*r^2) ≤
      110000000 * (d+1)^4 * r^4 := by
  have e : 58*(147*(1+(d+2))^2)^2 + 2*d*(147*(1+(d+2))^2) ≤ 110000000*(d+1)^4 := by
    linarith only [hd,sq_nonneg d,pow_nonneg hd 3,pow_nonneg hd 4]
  unfold allowance
  linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ r^4 by positivity)]

theorem RootChart.shortest_error (p : RootChart U o r) (a₀ : Cap U r) (hr : 0 < r)
    (sm : r ≤ 1/300) (low : d ≤ 2*r^4) (m : Moved U W d) (i : Axis)
    (y : Site M) (hx : Reached o x 1) :
    ‖along (direct U) (shortest y) (raw U i) x - slide y (angleCurl W i) x‖ ≤
      110000000 * (dist (locate y) (locate (0:Site M))+1)^4 * r^4 := by
  rw [← along_shortest,← shortest_length]
  exact (p.along_error a₀ hr sm low m i _ _ (t:=((shortest y).length:ℝ)+2)
    (by unfold Reached at hx; linarith only [hx])).trans (cost_fourth _ (Nat.cast_nonneg _))

#print axioms cost_fourth
#print axioms RootChart.shortest_error

end YMCS.Peak.Lattice
