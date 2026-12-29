import SeriesOnOrbits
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


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

variable (geo : Geometry s₁ s₂ τ h D K R D₀ δ₀ J₀ ρ t b d₀ y k)
    (ht : 0 < τ) (hl : 2 ≤ l.val) (upper : 0 < Λ)
    (ds : Conversion.Disk t J₀) (ang : J₀*t ≤ 1) (lo : 0 ≤ θ)
    (eq : s₂.r = s₁.r) (rate : s₂.r ≤ r)
    (dr : s₁.r ≤ r*(1/l.val)) (budget : BudgetAt s₁ r D R D₂ t)
    (grid : Grid l s₁.disk.data.pos t k L₀) (p : 0 ≤ T₀)

variable {z₀ : ℕ → Level} {S₀ W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
  {params : ℕ → Parameters} {c₁ d₁ d₂ : ℝ} {w₀ : ℕ}
  (past : Prefix l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n z₀)
  (links : ∀ i < n, Coupled s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ
    (z₀ i) (z₀ (i+1)) (S₀ i) (W i))
  (cut : ∀ i < n, cuts i ≤ y)
  (sched : Propagation.Assembly.Moving.Sequence.Schedule s₂ (fixedCost s₁ k R K + T₀)
    d₁ n z₀ cuts params)


def UniformDescription (s₁ s₂ : Scale l m₁ H₁) (R K t a d₀ τ : ℝ)
    (cuts : ℕ → ℝ) (k : ℤ) (L₀ T₀ : ℝ) (n : ℕ) (z₀ : ℕ → Level)
    (W : ∀ i, Sub (z₀ i) (z₀ (i+1))) :=
  ∃ g : ∀ i, Rule (z₀ i) (z₀ (i+1)),
    let x := YMCS.AnalyticHistory.iterate (M := fun i => (z₀ i).grid) W g 0
    (∀ i < n, Accounts s₂.disk.data.pos (t/2) L₀ (W i) (x i) (g i (x i)) (x (i+1))) ∧
    ∀ j ≤ n, RealStored s₂.disk.data.pos (t/2) T₀ (x j) ∧
      Described (WithRows t a d₀ k z₀ x) s₁ s₂ R K t a d₀ τ cuts (z₀ 0).grid (z₀ 0).coupling k j (z₀ j) (x j)

include geo in
theorem describe_all :
    ∃ a, 0 < a ∧ a < d₀ ∧ ∀ {n : ℕ} {z₀ : ℕ → Level}
      {W : ∀ i, Sub (z₀ i) (z₀ (i+1))} {L₀ T₀ : ℝ} {cuts : ℕ → ℝ},
      Prefix l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n z₀ →
      (∀ i < n, cuts i ≤ a * scaleHigh s₂) →
      Iteration s₁ s₂ R K t b d₀ τ cuts k n L₀ T₀ z₀ W →
      UniformDescription s₁ s₂ R K t a d₀ τ cuts k L₀ T₀ n z₀ W := by
  obtain ⟨a,p,q,ab,f⟩ := common_description geo
  refine ⟨a,p,q,?_⟩
  rintro n z W₁ L₁ T₀ cuts past cap ⟨g,j,s,w⟩
  let x := YMCS.AnalyticHistory.iterate (M := fun i => (z i).grid) W₁ g 0
  let test := WithRows t a d₀ k z x
  have prove (i : ℕ) (hi : i ≤ n) : Follows test t d₀ k i (z i) (x i) :=
    fun _ j _ u o => ⟨x i,rfl,f (past.2.1 _ hi) j u o⟩
  have follow (i : ℕ) (hi : i ≤ n) :
      Recovered test s₁ s₂ R K t b d₀ τ cuts (z 0).grid (z 0).coupling k i (z i) (x i) := by
    induction i with
    | zero => exact initial_recovery geo past.1 cuts (prove _ hi)
    | succ i ih =>
      have h₁ := Nat.le_of_succ_le hi
      exact j i hi (x i) (x (i+1)) (s i h₁).1.1 (w i hi) (ih h₁) (prove _ hi)
  refine ⟨g,w,fun i hi => ⟨s i hi,?_⟩⟩
  obtain ⟨I,J,T,o,hj,c,u,r⟩ := follow i hi
  obtain ⟨T₀,r₀⟩ := o.lower p ab (fun r g => cap r (lt_of_lt_of_le g hi))
  exact ⟨I,J,T₀,r₀,f (past.2.1 _ hi) hj u r⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
