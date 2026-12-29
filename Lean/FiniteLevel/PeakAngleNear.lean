import PeakAngleRelative
/-!
# All partial updates stay in the same chart with weighted quadratic size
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
theorem RootChart.step (p : RootChart U o r) (hr : 0 < r) (sm : r ≤ 1)
    (low : d ≤ 2*r^4) (m : Moved U W d) (e : Site M × Axis) :
    op.d (W e) 1 ≤ 150*r ∧
    op.d (W e) 1 ≤ 150*(1+dist (locate o) (locate e.1))^2*r^2 := by
  have a := (op.triangle (W e) (U e) 1).trans (add_le_add (m e) le_rfl)
  constructor
  · linarith only [a,low,p.small e,pow_le_of_le_one hr.le sm (show 4 ≠ 0 by decide),hr]
  have y : r^2 ≤ (1+dist (locate o) (locate e.1))^2*r^2 :=
    le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right dist_nonneg))
  linarith only [a,low,p.local_bound e,y,pow_le_pow_of_le_one hr.le sm (show 2 ≤ 4 by decide),
    sq_nonneg r]

theorem RootChart.spin (p : RootChart U o r) (hr : 0 < r) (sm : r ≤ 1/300)
    (low : d ≤ 2*r^4) (m : Moved U W d) (i : Axis) :
    ‖colors (Vacuum.coord W) i o - colors (Vacuum.coord U) i o - Lattice.spin U W i o‖ ≤
      900*d*r^2 := by
  have a : op.d (U (o,i)) 1 ≤ 150*r^2 := by
    have b₀ := p.local_bound (o,i)
    simp only [dist_self,add_zero,one_pow] at b₀
    linarith only [b₀,sq_nonneg r]
  have b := (p.step hr (by linarith) low m (o,i)).2
  simp only [dist_self,add_zero,one_pow,mul_one] at b
  rw [angleVec_at,angleVec_at]
  have y : 150*r^2 ≤ 1 := by
    linarith only [pow_le_of_le_one hr.le (by linarith) (show 2 ≠ 0 by decide),sm]
  exact (angle_relative a b y (m _)).trans_eq (by ring)

#print axioms RootChart.step
#print axioms RootChart.spin

end YMCS.Peak.Lattice
