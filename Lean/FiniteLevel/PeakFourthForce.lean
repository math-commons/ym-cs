import PeakFourthBackward
/-!
# The local covariant current predicts the linearized force of either angular endpoint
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
theorem Fourth.current_bound (q : Fourth C K) (hk : 0 ≤ K) (a₀ : Cap U r) (i : Axis) (x : Site M) :
    ‖current U 1 (fieldResponse (plaquettePaths C) U) i x‖ ≤ 4*(K*r^2) :=
  current_size U (fun j => (pi_norm_le_iff_of_nonneg (by positivity)).mpr (q.point a₀ j)) i x

theorem Fourth.linearize (q : Fourth C K) (hk : 0 ≤ K) (p : RootChart U o r) (a₀ : Cap U r)
    (hr : 0 < r) (sm : r ≤ 1/300) (low : d ≤ 2*r^4) (m : Moved U W d) (i : Axis) :
    ‖actionForce C (colors (Vacuum.coord W)) i o + current U 1 (fieldResponse (plaquettePaths C) U) i o‖
      ≤ 442000000*K*r^4 := by
  rw [schur_identity,Pi.neg_apply,Pi.neg_apply,neg_add_eq_sub,current_cyclic,Pi.sub_apply]
  let F := fieldResponse (plaquettePaths C) U
  change ‖Shift.curl 1 (backwards (direct U)) F (i+1) (i+2) o - _‖ ≤ _
  rw [Shift.curl,Pi.sub_apply,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans
    ((add_le_add (q.backward hk p a₀ hr sm low m _ _) (q.backward hk p a₀ hr sm low m _ _)).trans_eq
      (by ring))

#print axioms Fourth.linearize
#print axioms Fourth.current_bound

end YMCS.Peak.Lattice
