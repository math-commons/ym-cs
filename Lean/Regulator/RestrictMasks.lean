import RestrictDisk
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Comparison
variable {T : Axis → Series Axis}

open MeasureTheory
open Forest (LawIndex component Profile)
variable {δ ε m H : ℝ} {u : Sequence l τ hr m t}
  {N : Shape} {β₀ : ℝ} {k : ℤ} {cuts : ℕ → ℝ}
  {n : ℕ} {E : Branch l M β τ A} {J : Laws (fine l M)}


open ScoreRows.Propagation.Assembly.Moving
def exactMasks (E : Branch l M β τ A) (J : Field (fine l M) → ℂ) (ε δ : ℝ) (a : Space M)
    (z : Free l M → Finset (Free l M) → ℂ) :=
  ∃ W : Form (leftAction E a),
    YMCS.RootSplit.Data (maskedValue (A := normalizedAction β A) (R := lift a)
      (U := E.center (lift a)) (τ := τ) W J ε δ) z

def restrictPieces (d : ℝ) (L : Pieces l M) : Pieces l M :=
  fun i Q => dilate d (L i Q)

lemma pieces_down {L : Pieces l M} (h : prices hr K L) (p : 0 < d) (a : d ≤ 1) :
    prices hr K (restrictPieces d L) :=
  fun i => (sum_le_sum (fun Q _ => radial_price _ (L i Q) p a)).trans (h i)

theorem MaskedLogs.restrict {v w : Ledger} {κ ξ : ℝ}
    (h : MaskedLogs w.rate.le κ w.ρ ε δ E J)
    (e : FitsIn v w) (p : 0 < ε) (a : 0 < ξ) (b : ξ ≤ κ) :
    MaskedLogs v.rate.le ξ v.ρ ε δ E J := by
  have c := div_pos v.pos w.pos
  have q := (div_le_one w.pos).mpr e.1
  intro i
  obtain ⟨L,f,z,hg⟩ := h i
  have k := pieces_down (f.slower v.rate.le e.2.1) c q
  refine ⟨_,fun j => (k j).trans
    (pow_le_pow_left₀ (div_pos p (a.trans_le b)).le (div_le_div_of_nonneg_left p.le a b) 2),?_,?_⟩
  · intro u hu
    have h₀ : exactMasks E (component J i) ε δ (atField w.ρ ((v.ρ/w.ρ) • u))
        (fun j Q => evaluateReal (L j Q) ((v.ρ/w.ρ) • u)) := z _ (scale_box u hu c q)
    rw [raw_radial u w.pos] at h₀
    simp only [maskData,restrictPieces,read_radial c q u hu]
    exact h₀
  intro u u' hu hv g e' j Q
  rw [restrictPieces,read_radial c q u hu,read_radial c q u' hv]
  apply hg _ _ (scale_box _ hu c q) (scale_box _ hv c q) g _ j Q
  rwa [raw_radial _ w.pos,raw_radial _ w.pos]

end
end YMCS.Torus.Vacuum.Slice.Continuation
