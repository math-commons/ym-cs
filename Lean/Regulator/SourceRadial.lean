import ResponseColumns
/-! Converting a diameter estimate to the precise radial source bound.
All periods, depths, branches and representatives are in one family. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open YMCS.Variation Assembly.Smoothing.MatrixData
variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
open Continuation
open Real
variable {b r : ℝ} {e : Site M × Axis} {T : Series (Letter l M)}
open RootGauge Infinitesimal Assembly.Smoothing
variable {I J : Type} {R : ℝ}
namespace SmoothedStep
variable (Y : I → SmoothedStep l τ r R) (hr : 0 < r) (hR : 0 ≤ R)
    (a b c d : ∀ i, AngleSlot (Y i).s.M) (o : ∀ i, AngleSlot (fine l (Y i).s.M))
    (ht : 0 < τ)

def OnMarks (l : ℕ+) (τ r R : ℝ) (p : ℕ) : Prop :=
  ∀ (I : Type) (Y : I → SmoothedStep l τ r R)
    (a : ∀ i, AngleSlot (Y i).s.M) (v : ∀ i, ListOf (Y i).s.M p),
    Tight (fun i => insert ((Y i).mark (a i)) (Set.range fun j => (Y i).mark (v i j)))
      (fun i => RootGauge.source p (Y i).s.B (Y i).S (a i) (v i))

lemma radial_envelope (y : SmoothedStep l τ r R)
    (a : AngleSlot y.s.M) (v : ListOf y.s.M p) {s : ℝ} (hs : 0 < s) :
    exp (-s * diam (insert (y.mark a) (Set.range fun j => y.mark (v j)))) ≤
      RootGauge.envelope (s/(p+1:ℝ)) a v := by
  let U := insert (y.mark a) (Set.range fun j => y.mark (v j))
  have b (j) : apart a (v j) ≤ diam U := by
    have h : dist (y.mark (v j)) (y.mark a) ≤ diam U :=
      dist_le_diam_of_mem (Set.toFinite _).isBounded (Or.inr ⟨j,rfl⟩) (Or.inl rfl)
    exact ((iso l y.s.M).dist_eq (locate (v j).1.1) (locate a.1.1)).ge.trans h
  rw [RootGauge.envelope,← exp_sum,← mul_sum]
  apply exp_le_exp.mpr
  have w := sum_le_sum (s := univ) (fun i _ => b i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at w
  have u := w.trans (mul_le_mul_of_nonneg_right
    (show (p:ℝ) ≤ p+1 by linarith) diam_nonneg)
  change -s * diam U ≤ _
  apply le_trans _ (mul_le_mul_of_nonpos_left u (by exact neg_nonpos.mpr (by positivity)))
  rw [← mul_assoc,neg_mul (s/(p+1:ℝ)),div_mul_cancel₀ _ (by positivity)]

theorem sources_of_marks (h : OnMarks l τ r R p) : Sources l τ r R p := by
  let I := Σ y : SmoothedStep l τ r R, AngleSlot y.s.M × ListOf y.s.M p
  obtain ⟨s,K,d,k,t⟩ := h I (fun i => i.1) (fun i => i.2.1) (fun i => i.2.2)
  refine ⟨s/(p+1:ℝ),K,by positivity,k,?_⟩
  intro n M β C F st B _ P S q a v
  let y : SmoothedStep l τ r R := ⟨⟨M,n,β,C,F,st,B⟩,P,S,q⟩
  exact (t ⟨y,a,v⟩).trans (mul_le_mul_of_nonneg_left (radial_envelope y a v d) k)

end SmoothedStep
end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
