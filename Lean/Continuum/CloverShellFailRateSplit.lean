import CloverShellFailRateRoute
/-! Split at a fixed number of initial rejections, with no dependence on the number of later integrations. -/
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

def Channel.steps : {M : Shape} → Channel N M → ℕ
  | _, .stay => 0
  | _, .step A _ _ => A.steps + 1

def Channel.earlyCost (j : ℕ) (T : Field N → ℂ) : {M : Shape} → Channel N M → ℝ
  | _, .stay => 0
  | _, .step A c hs =>
      A.earlyCost j T + if A.steps < j then eventCost (c.fail hs) (A.send T) else 0

def Channel.lateCost (j : ℕ) (T : Field N → ℂ) : {M : Shape} → Channel N M → ℝ
  | _, .stay => 0
  | _, .step A c hs =>
      A.lateCost j T + if A.steps < j then 0 else eventCost (c.fail hs) (A.send T)

lemma Route.steps (r : Route p n F W I J A) : A.steps = n := by
  induction r with
  | bare => rfl
  | next _ c h e v ih => rw [Channel.steps,ih]

lemma Channel.split (A : Channel N M) (j : ℕ) (T : Field N → ℂ) :
    A.failures T = A.earlyCost j T + A.lateCost j T := by
  induction A with
  | stay => simp [Channel.failures,Channel.earlyCost,Channel.lateCost]
  | step _ _ _ ih =>
    rw [Channel.failures,Channel.earlyCost,Channel.lateCost,ih]
    split <;> ring

lemma Channel.early_nonneg (A : Channel N M) (j : ℕ) (T : Field N → ℂ) :
    0 ≤ A.earlyCost j T := by
  induction A with
  | stay => exact le_rfl
  | step before c hs ih =>
    rw [Channel.earlyCost]
    refine add_nonneg ih ?_
    split
    · exact integral_nonneg fun U => mul_nonneg (norm_nonneg _) ((c.fail hs).lo U)
    exact le_rfl
end MarkFlow

end YMCS.Marked.Shell
end
