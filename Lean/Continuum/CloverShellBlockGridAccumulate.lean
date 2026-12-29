import CloverShellBlockGridPropagate
/-! Add the three event bounds together before evaluating the quadratic inequality. -/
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
variable {f : Comparison.Test M} {S : Field M → ℂ} {V : Field M → ℝ}

def spent (A : Channel N M) (u : Field N → ℝ) :=
  (∫ U, u U ∂prior N) - ∫ V, Channel.carry u true A V ∂prior M

lemma Channel.fail_pair (A : Channel N M) (h : W.good) :
    Pair (A.failures W.a : ℂ) (spent A W.e) (spent A W.p) := by
  induction A with
  | stay =>
    simp only [Channel.failures,Complex.ofReal_zero,spent,Channel.carry,sub_self]
    exact Pair.make le_rfl le_rfl (by simp)
  | @step l M s before c hs ih =>
    obtain ⟨_,Y,r,_,z,e,p⟩ := before.evolve W
    have v := event_pair (c.fail hs) (r.pairs h).1
    rw [Comparison.Test.pure,Comparison.Test.doubled,failed_value c hs Y.ie,
      failed_value c hs Y.ip,← z,← e,← p] at v
    have x := ih.add v
    simp only [spent,sub_add_sub_cancel] at x
    rw [Channel.failures,Complex.ofReal_add]
    exact x

lemma final_value (t : ℝ) (h : Integrable u (prior N)) :
    (∫ U, u U * (Forest.exterior N t).w U ∂prior N) =
      (∫ U, u U ∂prior N) - ∫ V in Laws.flatSet N t, u V ∂prior N := by
  rw [← integral_indicator (Laws.visible N t),← integral_sub h (h.indicator (Laws.visible N t))]
  apply integral_congr_ae
  refine Eventually.of_forall fun U => ?_
  by_cases b : Forest.flat t U <;>
    simp [Laws.flatSet,Forest.exterior,Comparison.Test.restrict,Comparison.Test.sure,b]
end MarkFlow

end YMCS.Marked.Shell
end
