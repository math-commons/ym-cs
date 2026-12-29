import ForwardSize
set_option autoImplicit false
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
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}


lemma paid_slower {r₁ r₂ : ℝ} {h₁ : 0 ≤ r₁} {h₂ : 0 ≤ r₂} {A₀ : Field M → ℝ}
    (u : r₂ ≤ r₁) (p : Paid h₁ K y β A₀) : Paid h₂ K y β A₀ := by
  obtain ⟨G,v,agree⟩ := p
  refine ⟨G,fun i => ?_,agree⟩
  refine le_trans (WilsonFree.cost_le _ (w (fineMark M) h₁ {locate i}) ?_ _) (v i)
  exact fun _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right u Metric.diam_nonneg)

/-- Uniform response at zero on the very actions supplied by the
history. The target radius s can be chosen after the row constants. -/
theorem proxy_size {s : ℝ} (hl : 2 ≤ l.val) (ht : 0 < τ) (h : 0 < r)
    (k : 0 ≤ K) (w : 0 < y) (qt : 0 < q) (st : 0 < s) :
    ∃ u : ℝ, 0 < u ∧ ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)}
      {A P : Field (fine l M) → ℝ} {Q : Field M → ℝ} {B : Branch l M β τ A}
      {E : Branch l M β τ P} {m H r₀ D : ℝ}, Solved τ (fine l M) β C A →
      Proxy h.le K y β A P → AtCore B P Q E q m H r₀ D →
      ∀ V : Field M, Small u V → Small s (E.center V) := by
  obtain ⟨α,t,e,p,_,sol⟩ := proxy_solvers l ht
  let j := min r α
  have g : 0 < j := lt_min h e
  obtain ⟨ρ,o,_,le⟩ := ScoreRows.sizes l
  obtain ⟨b,f,bw,T,c⟩ := cap_recipe o w
  let D := mismatchPrice l (j+j) ρ
  have nn : 0 ≤ D := by unfold D mismatchPrice; positivity
  have price := fee_pos l g ht k nn
  obtain ⟨v,pv,solve⟩ := sol _ g (min_le_right _ _) _ _ f price
  obtain ⟨u,i,res⟩ := raw_size (τ := τ) l qt st p (show 0 < b/4 by positivity) pv g.le
  refine ⟨u,i,?_⟩
  intro M β C A P Q B E m H r₀ D₀ old pr core
  have hb := (Schur.history (tower_properties (data old).2.1).1).1
  obtain ⟨F,z,cost⟩ := assembly c o le g ht k hb hl w f bw
    (paid_slower (min_le_left _ _) pr.disk)
  exact res core pr.germ (solve old B pr.germ F z.value cost)

end
end YMCS.Torus.Vacuum.Slice.Continuation
