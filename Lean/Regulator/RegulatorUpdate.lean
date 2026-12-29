import RegulatorMaps
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}

open Conversion YMCS.Ward MeasureTheory YMCS.Vertices
namespace Sequence
variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {A₀ : Frame.Chart} {N : ℕ} {a : ℝ} (ha : 0 < a)
variable {v w : Level} {S W : Sub v w} {P₁ : Parameters}
  {T₁ L₁ : ℝ} {k₁ : ℤ} (μ₁ : Measure Colour.Triple) [μ₁.IsAddHaarMeasure]
  (hl : 2 ≤ l.val) (ht : 0 < τ) (p₀ : 0 < t)
  (eq : s₂.r = s₁.r)
  (coup : Coupled s₁ s₂ A₀ τ h D K R D₀ δ J₀ ρ t m Λ D₁ E q v w S W)

abbrev Rule (v w : Level) :=
  AnalyticHistory.Family v.grid → Addition w.grid

inductive Uses (s₁ s₂ : Scale l m₁ H₁) (τ R K t : ℝ) (k₁ : ℤ) (T₁ : ℝ)
    (μ₁ : Measure Colour.Triple) (P₁ : Parameters) :
    (v w : Level) → Sub v w → AnalyticHistory.Family w.grid → Rule v w → Prop where
  | of_rows {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
      {G : Dens (fine l M)} {Y : Dens M} (B : Branch l M β τ A)
      [LinearOrder (Free l M)] (W : AnalyticHistory.Map (fine l M) M)
      (det : AnalyticHistory.Family M) (V : SeriesMat l M)
      (L₂ : JointLift l M) (G₀ : JointSource l M)
      (a : TwoFields.Coarse.Ready s₂ (fixedCost s₁ k₁ R K + T₁) P₁)
      (lifted : LiftGerm B t (scaleHigh s₂) V L₂)
      (tested : TestedRows s₁ B W V t (scaleHigh s₂) k₁ R K G₀ L₂)
      (i : ∀ x, AnalyticHistory.fits s₂.disk.data.pos x T₁ →
        Interaction s₂ B W V t k₁ (fixedCost s₁ k₁ R K + T₁) x
          (G₀ + TwoFields.inserted x L₂)) :
      Uses s₁ s₂ τ R K t k₁ T₁ μ₁ P₁ ⟨fine l M,β,C,A,G⟩
        ⟨M,β/l.val,Schur.step l M τ C,B.output,Y⟩ W det (addIncoming μ₁ det G₀ L₂ a)

include coup in
theorem Coupled.close :
    CloseMaps s₁.disk.data.pos (cellCost s₁.r l) (Conversion.expense ρ R J₀ δ) S W := by
  cases coup with
  | of_step _ _ _ _ _ _ _ _ _ _ _ _ _ pr =>
    exact pr.2.2.2.2.2.2.2.1

include ht p₀ hl coup in
theorem Coupled.update
    (n : 0 ≤ T₁) (a : TwoFields.Coarse.Ready s₂ (fixedCost s₁ k₁ R K + T₁) P₁)
    (det : AnalyticHistory.Family w.grid) (cost : AnalyticHistory.fits s₂.disk.data.pos det L₁)
    (cov : ∃ D, Invariant D (t/2) det) :
    ∃ g, Supplies s₂.disk.data.pos (t/2) T₁ L₁ W g ∧ Uses s₁ s₂ τ R K t k₁ T₁ μ₁ P₁ v w W det g := by
  cases coup with
  | @of_step M β C A G Y B old _ _ _ _ _ _ _ W _ _ V proof =>
    letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
      (Fintype.equivFin _).injective
    obtain ⟨_,_,_,_,_,_,_,_,_,_,f⟩ := proof
    obtain ⟨G₀,u,p,e⟩ := Feeds.supply old p₀ ht μ₁ det hl f k₁ n a cost cov
    exact ⟨_,p,.of_rows B W det V _ G₀ a f.1 u e⟩

end Sequence
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
