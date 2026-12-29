import CloverShellTailAssemble
/-! Replace the exact local means inside the original signed product. No marked convergence hypothesis enters this comparison. -/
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

def centeredOn (H : Reading) (q : Mesh 1) (P : Label) (x : Site q.sides) (U : Field q.sides) :=
  (Y (beta 1 q.a) U x P - meanOn H q P x)/(q.a:ℂ)^3

def blockWord (H : Reading) (q : Mesh 1) (P : Fin n → Label)
    (x : Fin n → Site q.sides) (U : Field q.sides) := ∏ j, centeredOn H q (P j) (x j) U

def offsetMean (H : Reading) (k : ℤ) (q : Mesh 1) (P : Label) (x : Site q.sides) :=
  (meanOn H q P x - target (beta 1 q.a) k P x)/(q.a:ℂ)^3

lemma change_centers (H : Reading) (k : ℤ) (P : Fin n → Label) (o : Observation 1 n) :
    expectation (beta 1 o.grid.a) k (blockWord H o.grid P o.node) =
      assemble 1 (fun s => localRead k (P ∘ slots s) (subObs o (slots s)))
        (fun j => offsetMean H k o.grid (P j) (o.node j)) := by
  let f := fun j => localQ o.grid.a (beta 1 o.grid.a) k (P j) (o.node j)
  have hf (j) : Continuous (f j) :=
    ((Y_continuous _ _ _).sub continuous_const).div_const _
  refine Eq.trans ?_ (add_const f hf (fun j => offsetMean H k o.grid (P j) (o.node j))
    (beta 1 o.grid.a) k)
  apply congrArg (expectation (beta 1 o.grid.a) k)
  funext U
  apply prod_congr rfl
  intro j _
  simp only [f,centeredOn,localQ,offsetMean,← sub_div,sub_sub_sub_cancel_right]

end MarkFlow

end YMCS.Marked.Shell
end
