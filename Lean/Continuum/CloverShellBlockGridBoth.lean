import CloverShellBlockGridFields
/-! One pair of histories controls both conditions, with arbitrary labels, sites, seam crossings, lifts and references. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
variable {q r : Mesh 1} {C : Channel q.sides M} {D₂ : Channel r.sides M}

def Both (p : Setup l τ k) (q r : Mesh 1) (C : Channel q.sides M) (D₂ : Channel r.sides M)
    (J I : Laws M) (ε : ℝ) :=
  |firstReal k r - firstReal k q| ≤
    depthCost p C D₂ (beta 1 q.a) (beta 1 r.a) J I ε (diagonalMark k q) (diagonalMark k r) ∧
  ∀ n : ℕ, ∀ P : Fin n → Label, ∀ x : Fin n → Site q.sides, ∀ y : Fin n → Site r.sides,
  ∀ s t : Fin n → Axis → ℤ,
    ‖localRead k P ⟨r,y,t⟩ - localRead k P ⟨q,x,s⟩‖ ≤
      depthCost p C D₂ (beta 1 q.a) (beta 1 r.a) J I ε (productMark k q P x) (productMark k r P y)

theorem both_estimates (a : Active p C (beta 1 q.a) J) (b : Active p D₂ (beta 1 r.a) I)
    (v : Relative p J I ε) : Both p q r C D₂ J I ε := by
  constructor
  · have d := two_cutoffs a b v (diagonal_cont k q) (diagonal_cont k r) (grid_nz k q) (grid_nz k r)
    rw [diagonal_read,diagonal_read,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at d
    exact d
  intro n P x y s t
  exact two_cutoffs a b v (product_cont k q P x) (product_cont k r P y) (grid_nz k q) (grid_nz k r)
end MarkFlow

end YMCS.Marked.Shell
end
