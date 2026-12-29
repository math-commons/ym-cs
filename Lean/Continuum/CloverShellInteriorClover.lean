import CloverShellInteriorChart
/-! The physical diagonal, individual components and arbitrarily centered words may all be evaluated on the free-link chart. -/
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
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}
open Real
variable {P : ℝ}
variable {rule : Protection}
open Torus.Vacuum.Slice

lemma invariant_clover (q : Mesh 1) (x : Site q.sides) (P : Label) :
    invariantTest (fun U => Torus.Y (beta 1 q.a) U x P) :=
  ⟨Y_continuous _ _ _,fun g U => Y_rotated g U _ _ _⟩

lemma invariant_diagonal (q : Mesh 1) (k : ℤ) :
    invariantTest (diagonalMark k q) :=
  ⟨diagonal_cont _ _,fun g U => by simp only [diagonalMark,Torus.Q,Y_rotated]⟩

lemma invariant_product (q : Mesh 1) (k : ℤ) (P : Fin n → Label) (x : Fin n → Site q.sides) :
    invariantTest (productMark k q P x) :=
  ⟨product_cont _ _ _ _,fun g U => by simp only [productMark,localQ,Y_rotated]⟩

lemma invariant_centered (q : Mesh 1) (H : Reading) (P : Fin n → Label) (x : Fin n → Site q.sides) :
    invariantTest (blockWord H q P x) := by
  refine ⟨?_,fun g U => by simp only [blockWord,centeredOn,Y_rotated]⟩
  exact continuous_finsetProd _ fun _ _ => ((Y_continuous _ _ _).sub continuous_const).div_const _

def chartRatio (t : ℝ) (p : Setup l τ k) (m₀ : ℕ+) (ρ θ : ℝ) (q : Mesh 1) (T : Field q.sides → ℂ) :=
  if h : ∃ A, Available p m₀ ρ θ q A then
    let F := beta 1 (parentAt l θ q).a
    chartCapture l t F h.choose (fun U => density (beta 1 q.a) k U * T U) /
      chartCapture l t F h.choose (density (beta 1 q.a) k)
  else 0

end MarkFlow

end YMCS.Marked.Shell
end
