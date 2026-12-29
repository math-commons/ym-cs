import PeakFrameRoot
/-!
# Reduce the fixed-radius estimate to a single rooted inequality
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
def RootLaw (paths : Axis → List (Tap Axis)) (A₀ : Field M → ℝ) (r J : ℝ) :=
  ∀ (U Y W : Field M) (e : Site M × Axis), RootChart U e.1 r → Cap U r →
    ∀ d, 0 ≤ d → d ≤ 2*r^4 → AtEdge U Y W e d →
      A₀ W - A₀ Y ≤ billAt paths U W e + J*r^4*d

theorem Cap.rotated (v : Cap U r) (γ : Frames M) : Cap (rotate γ U) r := by
  intro x i j
  rw [face_rotated,← op.right (γ x) _ 1,mul_assoc,inv_mul_cancel,mul_one,one_mul]
  simpa using (op.left (γ x) (Torus.face U x i j) 1).trans_le (v x i j)

theorem RootLaw.current_at (a : RootLaw paths A₀ r J)
    (law : ∀ (γ : Frames M) U, A₀ (rotate γ U) = A₀ U)
    (hr : 0 < r) (sm : r ≤ 1/16) (wide : Wide M r 1) :
    CurrentAt paths A₀ r (3*J) := by
  apply EdgeLaw.simultaneous
  intro U z d hd low Y W e t
  obtain ⟨γ,f⟩ := z.root e.1 hr sm wide
  have v := a _ _ _ e f (z.cap.rotated γ) d hd low (t.rotate_all γ)
  rwa [law,law,bill_rotate] at v

#print axioms Cap.rotated
#print axioms RootLaw.current_at

end YMCS.Peak.Lattice
