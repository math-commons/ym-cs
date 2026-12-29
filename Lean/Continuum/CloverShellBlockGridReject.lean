import CloverShellBlockGridLoss
/-! An unnormalized insertion may be complex. Compare its total and its accepted integral using two positive losses. -/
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

def capture (A : Channel N M) (t : ℝ) (T : Field N → ℂ) :=
  ∫ U in Laws.flatSet M t, A.send T U ∂prior M

def rejected (A : Channel N M) (t : ℝ) (u : Field N → ℝ) :=
  (∫ U, u U ∂prior N) - ∫ V in Laws.flatSet M t, Channel.carry u true A V ∂prior M

theorem loss_squared (A : Channel N M) (h : W.good) (t : ℝ) :
    ‖W.trace - capture A t W.a‖^2 ≤ rejected A t W.e * rejected A t W.p := by
  obtain ⟨X,Y,r,_,d,e,q⟩ := A.evolve W
  have i := (pow_le_pow_left₀ (norm_nonneg _) (X.diff_trace (Y.inner t)) 2).trans
    (loss_product r h t)
  have a : X.trace = W.trace := r.totals.1
  have b : (Y.inner t).zE = ∫ V in Laws.flatSet M t, Y.e V ∂prior M :=
    integral_indicator (Laws.visible M t)
  have c : (Y.inner t).zP = ∫ V in Laws.flatSet M t, Y.p V ∂prior M :=
    integral_indicator (Laws.visible M t)
  rw [a,Laws.inner_trace,b,c] at i
  rw [capture,Channel.send,d,rejected,rejected,e,q]
  exact i

lemma losses_nonneg (A : Channel N M) (h : W.good) (t : ℝ) :
    0 ≤ rejected A t W.e ∧ 0 ≤ rejected A t W.p := by
  obtain ⟨X,Y,r,_,_,e,q⟩ := A.evolve W
  have i := (inner_pair r h t).2
  rw [rejected,rejected,e,q,← r.totals.2.1,← r.totals.2.2,
    ← integral_indicator (Laws.visible M t),← integral_indicator (Laws.visible M t)]
  exact ⟨sub_nonneg.mpr (integral_mono (Y.inner t).ie X.ie
    fun U => sub_nonneg.mp (i U).left),sub_nonneg.mpr (integral_mono (Y.inner t).ip X.ip
    fun U => sub_nonneg.mp (i U).right)⟩
end MarkFlow

end YMCS.Marked.Shell
end
