import WindowSection
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

namespace Laws

structure Regular (Y : Laws M) : Prop where
  a : Admitted Y.a
  e : Admitted (fun U => (Y.e U:ℂ))
  p : Admitted (fun U => (Y.p U:ℂ))

theorem start_regular (M : Shape) (β : ℝ) (k : ℤ) : (start M β k).Regular :=
  ⟨Slice.signed β k,Slice.empty β,Slice.doubled β k⟩

variable {Y : Laws (fine l M)} (D : Window l M) (hs : 0 ≤ s)

theorem Regular.step (h : Y.Regular) : (Y.out D.cut hs).Regular := by
  refine ⟨D.closed h.a hs,?_,?_⟩
  · simp only [out,D.cast]
    exact D.closed h.e hs
  · simp only [out,D.cast]
    exact D.closed h.p hs

theorem Regular.actual (h : Y.Regular) (V : Field M) :
    (Y.out D.cut hs).a V =
        ∫ z in D.fiber V, kernel l M s (restore l M z) V • Y.a (restore l M z)
          ∂law (Free l M) ∧
    (Y.out D.cut hs).e V =
        ∫ z in D.fiber V, kernel l M s (restore l M z) V * Y.e (restore l M z)
          ∂law (Free l M) ∧
    (Y.out D.cut hs).p V =
        ∫ z in D.fiber V, kernel l M s (restore l M z) V * Y.p (restore l M z)
          ∂law (Free l M) :=
  ⟨D.section_eq h.a s V,D.real_section h.e s V,D.real_section h.p s V⟩
end Laws

inductive Physical {N : Shape} (W : Laws N) :
    {M : Shape} → Laws M → Laws M → Prop where
  | start : Physical W W W
  | step {l : ℕ+} {M : Shape} {s : ℝ} {X Y : Laws (fine l M)}
      (before : Physical W X Y) (D : Window l M) (hs : 0 ≤ s) :
      Physical W (X.out (Cut.whole l M) hs) (Y.out D.cut hs)

namespace Physical
variable {N : Shape} {W : Laws N} {X Y : Laws M}

theorem run (h : Physical W X Y) : Run W X Y := by
  induction h with
  | start => exact .start
  | step _ D hs ih => exact .step ih D.cut hs

theorem regular (h : Physical W X Y) (hW : W.Regular) : Y.Regular := by
  induction h with
  | start => exact hW
  | step _ D hs ih => exact ih.step D hs

theorem canonical {β : ℝ} {k : ℤ} (h : Physical (Laws.start N β k) X Y) :
    Y.Regular ∧ Y.good ∧ (X.sub Y).good ∧
    (∫ V, X.a V ∂prior M) = Z N β k :=
  ⟨h.regular (Laws.start_regular _ _ _),(h.run.pairs (Laws.initial _ _ _)).1,
    (h.run.pairs (Laws.initial _ _ _)).2,h.run.totals.1⟩

end Physical

end
end YMCS.Torus.Vacuum.Comparison
