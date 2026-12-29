import CloverShellBlockGridChannel
/-! The full channel preserves all inserted integrals, and both paths preserve integrability. -/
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

lemma Channel.paid (A : Channel N M) (h : Integrable T (prior N)) (b : Bool) :
    Integrable (Channel.pass T b A) (prior M) := by
  induction A with
  | stay => exact h
  | @step l M s before c hs ih =>
    exact (if b then c else Cut.whole l M).int_apply hs ih

theorem Channel.integral (A : Channel N M) (h : Integrable T (prior N)) :
    (∫ U, A.full T U ∂prior M) = ∫ U, T U ∂prior N := by
  induction A with
  | stay => rfl
  | @step l M s before c hs ih =>
    exact (Cut.exact hs (before.paid h false)).trans ih

lemma read_run (r : ReadAt p γ D M F n J) :
    ∃ I : Laws M, Run (Torus.Vacuum.Slice.Continuation.Combined.Axial.source l k M F n) I J := by
  obtain ⟨_,v⟩ := r
  induction v with
  | start M β =>
    rw [Torus.Vacuum.Slice.Continuation.Combined.Axial.source,pow_zero,mul_one]
    exact ⟨_,.start⟩
  | @next n M β ε A P B E J H prev _ _ _ hs _ ih =>
    obtain ⟨I,i⟩ := ih
    have e : β / l.val * (l.val:ℝ)^(n+1) = β * l.val^n := by
      have x : 0 < (l.val:ℝ) := by exact_mod_cast l.pos
      rw [pow_succ]
      field_simp
    rw [Torus.Vacuum.Slice.Continuation.Combined.Axial.source,e]
    exact ⟨_,.step i H.cut hs⟩
end MarkFlow

end YMCS.Marked.Shell
end
