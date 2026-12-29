import CloverShellBlockGridGlobal
import CloverShellBlockGridInitial
/-! Both microscopic rejections are reduced to the same unmarked signed failure variation on the input lattice. -/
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
open Unpaired
variable {q : Mesh 1} {L : Period}

def firstCost (q : Mesh 1) (k : ℤ) (f : Comparison.Test q.sides) (c : ℂ)
    (T : Field q.sides → ℂ) :=
  eventCost f (fun U => density (beta 1 q.a) k U * (T U - c))

def firstVariation (q : Mesh 1) (k : ℤ) (f : Comparison.Test q.sides) :=
  f.variation (Laws.start q.sides (beta 1 q.a) k)

theorem early (k : ℤ) (h : L ∈ sizes) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L,
      ∀ (f : Comparison.Test q.sides) (c : ℂ),
        q.a^4 * firstCost q k f c (diagonalMark k q) ≤
          (17 + q.a^4 * ‖c‖) * firstVariation q k f ∧
        ∀ (n : ℕ) (P : Fin n → Label) (x : Fin n → Site q.sides),
        q.a^(4*n) * firstCost q k f c (productMark k q P x) ≤
          (17^n + q.a^(4*n) * ‖c‖) * firstVariation q k f := by
  filter_upwards [global_marks k h] with q v f c
  exact ⟨initial_cost f _ _ c (diagonal_cont _ _) (pow_nonneg q.pos.le _) v.1,
    fun n P x => initial_cost f _ _ c (product_cont _ _ _ _) (pow_nonneg q.pos.le _) (v.2 n P x)⟩
end MarkFlow

end YMCS.Marked.Shell
end
