import BareReadout
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}

open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.Degrees YMCS.Vertices
open YMCS.Ward
variable {τ : ℝ} (W : Form (Slice.bare l M τ energy 1 1))

variable {z m H β : ℝ} (s : Scale l m H) {k : ℤ}
    {D : Site (fine l M) → HighSeries l M}

open YMCS.RootCount YMCS.PhysicalRows YMCS.Ward.Path
variable {L : Origin l M → HighSeries l M} {P Q : Parameters} {C q : ℝ}

def detFlag (a : Label l M) : Bool :=
  match a.val.1 with
  | .inr (.inl _) => decide (2 ≤ deg a.val.2)
  | _ => false

lemma flagged (G : RootIndex l M → HighSeries l M) :
    ∀ a, detFlag a = true →
      2 ≤ (vertices s G).d a ∧ (vertices s G).d a = (vertices s G).p a := by
  rintro ⟨⟨(i|j|u),n⟩,h⟩ <;> simp [detFlag,vertices,powerAt,surplus]

def withDet (s : Scale l m H) (W : Form (Slice.bare l M τ energy 1 1)) (z : ℝ)
    (L : Origin l M → HighSeries l M) (D : Site (fine l M) → HighSeries l M) :=
  build s W z L (fun i => fromDegree 2 (D i))

lemma at_zero_entry (n : Slot l M →₀ ℕ) :
    entry n (0:HighSeries l M) = 0 := (projection n).map_zero

lemma strip_coeff (L : Origin l M → HighSeries l M) (D : Site (fine l M) → HighSeries l M)
    (z : ℝ) (a : Label l M) :
    (if detFlag a = false then coefficient s (withDet s W z L D) a else 0) =
      coefficient s (build s W z L 0) a := by
  rcases a with ⟨⟨i,n⟩,h⟩
  rcases i with i | j | u
  · rfl
  · by_cases b : 2 ≤ deg n <;>
      simp [detFlag,coefficient,withDet,build,fromDegree,select_entry,at_zero_entry,b]
  · rfl

lemma strip_terms (L : Origin l M → HighSeries l M) (D : Site (fine l M) → HighSeries l M)
    (P : Parameters) (z : ℝ) (X : Modes l M) :
    SourceRows.part (vertices s (withDet s W z L D)) P detFlag false X =
      ∑' a, (vertices s (build s W z L 0)).term P X a := by
  refine tsum_congr fun a => ?_
  have k := strip_coeff W s L D z a
  by_cases u : detFlag a = false
  · rw [if_pos u] at k ⊢
    simp only [Input.term,vertices,k]
    rfl
  · rw [if_neg u] at k ⊢
    simp only [Input.term,vertices,← k,smul_zero]

end
end YMCS.Torus.Vacuum.Comparison
