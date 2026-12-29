import PeakFourthForce
/-!
# Work at either angularWork is bounded by the original covariant link bill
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
variable {C : Schur.Cov M} {β τ : ℝ}
def differenceAt (Y W : Field M) (e : Site M × Axis) :=
  angleVec (W e) - angleVec (Y e)

def angularWork (C : Schur.Cov M) (Y W V : Field M) (e : Site M × Axis) :=
  ⟪actionForce C (colors (Vacuum.coord V)) e.2 e.1,differenceAt Y W e⟫

theorem Fourth.angularWork_le (q : Fourth C K) (hk : 0 ≤ K) (p : RootChart U e.1 r)
    (a₀ : Cap U r) (hr : 0 < r) (sm : r ≤ 1/300) (low : d ≤ 2*r^4)
    (z : AtEdge U Y₀ W e d) {V : Field M} (m : Moved U V d) :
    angularWork C Y₀ W V e ≤ billAt (plaquettePaths C) U W e + (2652003600*K)*r^4*d := by
  rcases e with ⟨x,i⟩
  let F := actionForce C (colors (Vacuum.coord V)) i x
  let B := current U 1 (fieldResponse (plaquettePaths C) U) i x
  let H := differenceAt Y₀ W (x,i)
  have hd : 0 ≤ d := (norm_nonneg _).trans (m (x,i))
  have y : ‖H‖ ≤ 6*d := by
    unfold H differenceAt
    rw [z.fresh]
    exact angle_lip ((p.small _).trans (by linarith))
      ((p.step hr (by linarith) low z.after _).1.trans (by linarith)) (z.after _)
  have g : ‖H - spin U W i x‖ ≤ 900*d*r^2 := by
    have b := p.spin hr sm low z.after i
    rw [angleVec_at,angleVec_at] at b
    unfold H differenceAt
    rw [z.fresh]
    exact b
  have t := (real_inner_le_norm (F+B) H).trans
    (mul_le_mul (q.linearize hk p a₀ hr sm low m i) y (norm_nonneg _) (by positivity))
  have u₁ := (neg_le_abs ⟪B,H-spin U W i x⟫).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (q.current_bound hk a₀ i x) g (norm_nonneg _) (by positivity)))
  rw [inner_add_left] at t
  rw [inner_sub_right] at u₁
  change ⟪F,H⟫ ≤ -⟪B,spin U W i x⟫ + _
  linarith only [t,u₁]

#print axioms Fourth.angularWork_le

end YMCS.Peak.Lattice
