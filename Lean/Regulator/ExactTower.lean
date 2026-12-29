import ExactBlocking
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}


open MeasureTheory
open scoped Classical
namespace Slice
open Cells Schur.Estimate LatticePaths

lemma signed (β : ℝ) (k : ℤ) : Admitted (density (N := M) β k) :=
  ⟨(density_continuous β k).measurable,density_integrable β k,fun g U => density_rotated g U β k⟩

lemma empty (β : ℝ) : Admitted (fun U : Field M => (gauge β U:ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp (gauge_continuous β).measurable,
    (gauge_integrable β).ofReal,fun g U => ?_⟩
  rw [gauge,gauge,energy_rotated]

lemma doubled (β : ℝ) (k : ℤ) : Admitted (fun U : Field M => (paired β k U:ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp
    ((gauge_continuous β).mul ((determinant_continuous k).norm.pow 2)).measurable,
    (paired_integrable β k).ofReal,fun g U => ?_⟩
  rw [paired,paired,gauge,gauge,energy_rotated,determinant_rotated]

/-- Each step is defined by the Haar integral over the free coordinates.
No frame variables appear in this definition. -/
def freePush (l : ℕ+) (M : Shape) (s : ℝ) (F : Field (fine l M) → ℂ) (V : Field M) :=
  ∫ z, integrand l M s F (restore l M z) V ∂law (Free l M)

inductive History {N : Shape} (F : Field N → ℂ) :
    {M : Shape} → (Field M → ℂ) → Prop where
  | start : History F F
  | advance {l : ℕ+} {M : Shape} {s : ℝ} {G : Field (fine l M) → ℂ}
      (before : History F G) (hs : 0 ≤ s) : History F (freePush l M s G)

theorem full {N : Shape} {F : Field N → ℂ} (h : Admitted F)
    {G : Field M → ℂ} (r : History F G) :
    Admitted G ∧ (∫ V, G V ∂prior M) = ∫ U, F U ∂prior N := by
  induction r with
  | start => exact ⟨h,rfl⟩
  | @advance l M s G _ hs ih =>
    have e : push l M s G = freePush l M s G := funext (ih.1.slice_formula s)
    rw [← e]
    exact ⟨ih.1.closed hs,(ih.1.total hs).trans ih.2⟩

theorem preserves_Z {N : Shape} {β : ℝ} {k : ℤ} {G : Field M → ℂ}
    (r : History (density (N := N) β k) G) :
    (∫ V, G V ∂prior M) = Z N β k := (full (signed β k) r).2

end Slice

end
end YMCS.Torus.Vacuum
