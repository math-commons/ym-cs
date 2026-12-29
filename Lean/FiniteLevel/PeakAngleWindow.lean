import PeakAngleCurl
/-!
# Bounds at every link reached by a signed path of a prescribed length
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
def Reached (o x : Site M) (t : ℝ) := dist (locate o) (locate x) ≤ t

lemma Reached.pos (h : Reached o x t) : 0 ≤ t := dist_nonneg.trans h

lemma Reached.up (h : Reached o x t) (i : Axis) :
    Reached o (Torus.step x i) (t+1) := by
  have b : dist (locate x) (locate (Torus.step x i)) ≤ 1 :=
    (dist_comm _ _).trans_le ((actualGrid M).hop _ _)
  exact (dist_triangle _ (locate x) _).trans (add_le_add h b)

lemma Reached.down (h : Reached o x t) (i : Axis) :
    Reached o (prior x i) (t+1) := by
  have b : dist (locate x) (locate (prior x i)) ≤ 1 := by
    simpa [prior] using (actualGrid M).hop (prior x i) i
  exact (dist_triangle _ (locate x) _).trans (add_le_add h b)

def allowance (t r : ℝ) := 147*(1+t)^2*r^2

lemma allowance_lb (ht : 0 ≤ t) (r : ℝ) : r^2 ≤ allowance t r :=
  le_mul_of_one_le_left (sq_nonneg _) (one_le_mul_of_one_le_of_one_le
    (by norm_num) (one_le_pow₀ (le_add_of_nonneg_right ht)))

lemma RootChart.cost (p : RootChart U o r) (h : Reached o x t) (i : Axis) :
    op.d (U (x,i)) 1 ≤ allowance t r := by
  refine (p.local_bound _).trans ?_
  unfold allowance
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl h) 2) (by norm_num)) (sq_nonneg _)

theorem RootChart.edge_test (p : RootChart U o r) (hr : 0 < r) (sm : r ≤ 1/300)
    (low : d ≤ 2*r^4) (m : Moved U W d) (h : Reached o x t) (i : Axis) :
    LinkTest (U (x,i)) (W (x,i)) (allowance t r) := by
  refine ⟨(p.small _).trans (by linarith),
    (p.step hr (by linarith) low m _).1.trans (by linarith),p.cost h _,(m _).trans (low.trans ?_)⟩
  rw [show r^4 = (r^2)^2 by ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (allowance_lb h.pos r) 2)
    (by norm_num)

#print axioms Reached.down
#print axioms RootChart.edge_test

end YMCS.Peak.Lattice
