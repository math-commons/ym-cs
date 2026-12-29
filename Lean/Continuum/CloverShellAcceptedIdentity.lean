import CloverShellAcceptedEvent
/-! Exact signed decomposition of the original integral with a separate term at each first failure. -/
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
variable {Y : Field N → ℂ} {f : Comparison.Test N}

def Channel.signedLoss (T : Field N → ℂ) : {M : Shape} → Channel N M → ℂ
  | _, .stay => 0
  | _, .step A c h => A.signedLoss T + signedEvent (c.fail h) (A.send T)

def Channel.corrections (d : ℝ) (W : Laws N) (T : Field N → ℂ) :
    {M : Shape} → Channel N M → ℝ → ℂ
  | _, .stay, _ => 0
  | _, @Channel.step _ l _ _ A c h, F =>
    A.corrections d W T (l.val*F) +
      signedExcess (c.fail h) (Real.exp (d/16*(l.val*F))) (A.send W.a) (A.send T)

lemma signed_step {s : ℝ} (c : Cut l M) (hs : 0 ≤ s)
    {S : Field (Torus.Cells.fine l M) → ℂ} (h : Integrable S (prior _)) :
    (∫ U, S U ∂prior _) - (∫ V, c.applyK s S V ∂prior M) = signedEvent (c.fail hs) S := by
  let Y : Laws (Torus.Cells.fine l M) :=
    ⟨S,fun _ => 0,fun _ => 0,h,integrable_zero _ _ _,integrable_zero _ _ _⟩
  exact Cut.rejection c hs Y

lemma Channel.signed_identity (A : Channel N M) (h : Integrable T (prior N)) :
    (∫ U, T U ∂prior N) - (∫ V, A.send T V ∂prior M) = A.signedLoss T := by
  induction A with
  | stay => exact sub_self _
  | @step l M s before c hs ih =>
    rw [Channel.signedLoss,← ih,← signed_step c hs (before.send_int h),sub_add_sub_cancel]
    rfl

lemma signed_last (t : ℝ) (h : Integrable T (prior N)) :
    (∫ U, T U ∂prior N) - (∫ U in Laws.flatSet N t, T U ∂prior N) =
      signedEvent (Forest.exterior N t) T := by
  rw [← integral_indicator (Laws.visible N t),← integral_sub h (h.indicator (Laws.visible N t))]
  apply integral_congr_ae
  refine Eventually.of_forall fun U => ?_
  by_cases b : Forest.flat t U <;>
    simp [Laws.flatSet,Forest.exterior,Comparison.Test.restrict,Comparison.Test.sure,b]

end MarkFlow

end YMCS.Marked.Shell
end
