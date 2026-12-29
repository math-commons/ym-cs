import CloverShellBlockGridTwo
/-! Specialize the cost to the reference-subtracted diagonal mark and to locally centered products of every order. -/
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
variable {N₂ : Shape} {A₂ : Channel N₂ M} {β₂ : ℝ} {T₂ : Field N₂ → ℂ}

def diagonalMark (k : ℤ) (q : Mesh 1) :=
  Q q.a (beta 1 q.a) k q.ref (diag 0) (0 : Site q.sides)

def productMark (k : ℤ) (q : Mesh 1) (P : Fin n → Label) (x : Fin n → Site q.sides)
    (U : Field q.sides) :=
  ∏ j, localQ q.a (beta 1 q.a) k (P j) (x j) U

lemma diagonal_cont (k : ℤ) (q : Mesh 1) : Continuous (diagonalMark k q) :=
  ((Y_continuous _ _ _).sub continuous_const).div_const _

lemma product_cont (k : ℤ) (q : Mesh 1) (P : Fin n → Label) (x : Fin n → Site q.sides) :
    Continuous (productMark k q P x) :=
  continuous_finsetProd _ fun _ _ => ((Y_continuous _ _ _).sub continuous_const).div_const _

lemma diagonal_read (k : ℤ) (q : Mesh 1) :
    expectation (beta 1 q.a) k (diagonalMark k q) = (firstReal k q : ℂ) :=
  (single_eq _ _ _ _ (grid_nz k q)).trans (first_real k q).symm

lemma product_read (k : ℤ) (P : Fin n → Label) (o : Observation 1 n) :
    expectation (beta 1 o.grid.a) k (productMark k o.grid P o.node) = localRead k P o :=
  rfl
end MarkFlow

end YMCS.Marked.Shell
end
