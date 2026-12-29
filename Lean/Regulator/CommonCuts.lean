import ThreeWeights
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}


open MeasureTheory
open scoped Classical

namespace Comparison
open Cells Slice

/-- First index unrestricted, second index restricted, starting
from the same actual three densities. -/
inductive Run {N : Shape} (W : Laws N) :
    {M : Shape} → Laws M → Laws M → Prop where
  | start : Run W W W
  | step {l : ℕ+} {M : Shape} {s : ℝ} {X Y : Laws (fine l M)}
      (before : Run W X Y) (c : Cut l M) (hs : 0 ≤ s) :
      Run W (X.out (Cut.whole l M) hs) (Y.out c hs)

namespace Run
variable {N : Shape} {W : Laws N} {X Y : Laws M} (r : Run W X Y)
include r

theorem pairs (h : W.good) : Y.good ∧ (X.sub Y).good := by
  induction r with
  | start =>
    refine ⟨h,fun U => ?_⟩
    simp only [Laws.sub,sub_self]
    exact Pair.make le_rfl le_rfl (by simp)
  | step _ c hs ih =>
    exact ⟨Laws.holds ih.1 c hs,Laws.losses ih.2 ih.1 c hs⟩

theorem totals :
    (∫ V, X.a V ∂prior M) = (∫ U, W.a U ∂prior N) ∧
    (∫ V, X.e V ∂prior M) = (∫ U, W.e U ∂prior N) ∧
    (∫ V, X.p V ∂prior M) = ∫ U, W.p U ∂prior N := by
  induction r with
  | start => exact ⟨rfl,rfl,rfl⟩
  | @step l M s X Y _ c hs ih =>
    exact ⟨(Cut.exact hs X.ia).trans ih.1,(Cut.exact hs X.ie).trans ih.2.1,
      (Cut.exact hs X.ip).trans ih.2.2⟩

theorem free_identity (h : Slice.Admitted W.a) :
    Slice.History W.a X.a := by
  induction r with
  | start => exact .start
  | @step l M s X Y _ c hs ih =>
    have g := (Slice.full h ih).1
    have e : (X.out (Cut.whole l M) hs).a = freePush l M s X.a :=
      (Cut.signed_eq s X.a).trans (funext (g.slice_formula s))
    rw [e]
    exact .advance ih hs

theorem subprobability (h : W.good) :
    (∫ V, Y.e V ∂prior M) ≤ (∫ U, W.e U ∂prior N) ∧
    (∫ V, Y.p V ∂prior M) ≤ ∫ U, W.p U ∂prior N := by
  rw [← r.totals.2.1,← r.totals.2.2]
  have q := (r.pairs h).2
  exact ⟨integral_mono Y.ie X.ie (fun V => sub_nonneg.mp (q V).left),
    integral_mono Y.ip X.ip (fun V => sub_nonneg.mp (q V).right)⟩

/-- Common-event Cauchy-Schwarz after any number of integrations, for
the surviving and the discarded subhistories separately. -/
theorem events (h : W.good) (w : Field M → ℝ) (hw : Measurable w)
    (lo : ∀ U, 0 ≤ w U) (hi : ∀ U, w U ≤ 1) :
    (∫ V, ‖Y.a V‖ * w V ∂prior M)^2 ≤
      (∫ V, Y.e V * w V ∂prior M) * (∫ V, Y.p V * w V ∂prior M) ∧
    (∫ V, ‖X.a V - Y.a V‖ * w V ∂prior M)^2 ≤
      (∫ V, (X.e V - Y.e V) * w V ∂prior M) *
      (∫ V, (X.p V - Y.p V) * w V ∂prior M) :=
  ⟨Laws.total_test (r.pairs h).1 w hw lo hi,Laws.total_test (r.pairs h).2 w hw lo hi⟩

/-- No division by the original trace or by a determinant. This bound
alone says nothing about the relative size of the two missing masses. -/
theorem missing (h : W.good) :
    ‖(∫ U, W.a U ∂prior N) - ∫ V, Y.a V ∂prior M‖^2 ≤
      ((∫ U, W.e U ∂prior N) - ∫ V, Y.e V ∂prior M) *
      ((∫ U, W.p U ∂prior N) - ∫ V, Y.p V ∂prior M) := by
  rw [← r.totals.1,← r.totals.2.1,← r.totals.2.2,← integral_sub X.ia Y.ia,
    ← integral_sub X.ie Y.ie,← integral_sub X.ip Y.ip]
  exact (Pair.integrate (r.pairs h).2 (X.sub Y).ia (X.sub Y).ie (X.sub Y).ip).bound

end Run

theorem canonical {N : Shape} {β : ℝ} {k : ℤ} {X Y : Laws M}
    (r : Run (Laws.start N β k) X Y) :
    Slice.History (density (N := N) β k) X.a ∧ Y.good ∧ (X.sub Y).good ∧
    ‖Z N β k - ∫ V, Y.a V ∂prior M‖^2 ≤
      ((∫ U, gauge β U ∂prior N) - ∫ V, Y.e V ∂prior M) *
      ((∫ U, paired β k U ∂prior N) - ∫ V, Y.p V ∂prior M) := by
  have h := Laws.initial N β k
  exact ⟨r.free_identity (Slice.signed _ _),(r.pairs h).1,(r.pairs h).2,r.missing h⟩

end Comparison

end
end YMCS.Torus.Vacuum
