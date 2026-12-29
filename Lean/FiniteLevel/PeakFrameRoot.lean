import PeakFrameScale
/-!
# Quadratic link size in the distance from one chosen site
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
open YMCS.Level.PureGuard.Tent YMCS.Ward.Path

structure RootChart (U : Field M) (o : Site M) (r : ℝ) : Prop where
  small : ∀ e, op.d (U e) 1 ≤ 147*r
  local_bound : ∀ e, op.d (U e) 1 ≤ 147*(1+dist (locate o) (locate e.1))^2*r^2

theorem Chart.root (p : Chart U r) (o : Site M) (hr : 0 < r) (sm : r ≤ 1/16)
    (wide : Wide M r 1) : ∃ γ : Frames M, RootChart (rotate γ U) o r := by
  obtain ⟨m,fit,room,far⟩ := tent_scale hr sm wide
  have a : Slice.Small (49*r) U := fun e => (p.links e).trans_lt (by linarith)
  have b₀ (j : ℕ) : Torus.near U o j (r^2) := fun _ _ i k => p.cap _ i k
  have b₁ := extended a (sq_nonneg r) (b₀ _) room
  have b₂ (e) : op.d (rotate (frame U o m) U e) 1 ≤ 147*r := by
    exact (b₁ e).le.trans_eq (by ring)
  refine ⟨_,b₂,?_⟩
  rintro ⟨y,i⟩
  let d₀ := dist (locate o) (locate y)
  by_cases f : (m:ℝ) ≤ d₀
  · exact (b₂ _).trans (by linarith only [far d₀ f])
  have hj : (↑⌊d₀⌋₊ : ℝ) ≤ d₀ := Nat.floor_le dist_nonneg
  have k₀ : ⌊d₀⌋₊ < m := by exact_mod_cast (hj.trans_lt (lt_of_not_ge f))
  have c₀ : Close o y ⌊d₀⌋₊ := fun j => Nat.le_floor
    (((actualGrid M).axis o y j).trans_eq (dist_comm _ _))
  refine (interior c₀ i fit k₀ (sq_nonneg r) (b₀ _)).trans ?_
  push_cast
  have w : 6*((⌊d₀⌋₊:ℝ)+1)+1 ≤ 7*(1+d₀) := by linarith only [hj,Nat.cast_nonneg (α:=ℝ) ⌊d₀⌋₊]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg r)
  linarith only [pow_le_pow_left₀ (by positivity) w 2,sq_nonneg (1+d₀)]

#print axioms Chart.root

end YMCS.Peak.Lattice
