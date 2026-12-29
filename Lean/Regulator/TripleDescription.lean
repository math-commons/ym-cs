import TriplePatchIdentity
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

namespace Combined
variable {j : ℤ} {C₁ : ℝ}
variable (geo : Geometry s₁ s₂ τ h D K R D₀ δ₀ J₀ ρ t b d₀ y k)
    (ht : 0 < τ) (hl : 2 ≤ l.val) (upper : 0 < Λ)
    (ds : Conversion.Disk t J₀) (ang : J₀*t ≤ 1) (lo : 0 ≤ θ)
    (eq : s₂.r = s₁.r) (rate : s₂.r ≤ r)
    (dr : s₁.r ≤ r*(1/l.val)) (budget : BudgetAt s₁ r D R D₂ t)
    (grid : ∀ k : ℤ, Grid l s₁.disk.data.pos t k (k.natAbs*C₁)) (p : 0 ≤ T₀)

variable {z₀ : ℕ → Level}

/-- Every prefix of one and the same nested integral retains its
own scalar and rows from a prescribed sequence of updates. -/
def Recorded (t a d₀ : ℝ) (k : ℤ) (u : Ledger z₀) : RecordTest :=
  fun i v J => ∃ x : Rows v.grid,
    (⟨v,x⟩ : Σ w : Level, Rows w.grid) = ⟨z₀ i,u.rows i⟩ ∧
    Expanded t a d₀ k i v x (u.scalar i) J

def Seen (s₁ s₂ : Scale l m₁ H₁) (R K t a d₀ τ : ℝ) (cuts : ℕ → ℝ)
    (k : ℤ) (i : ℕ) (u : Ledger z₀) :=
  ∃ I J T, RecordedRun (Recorded t a d₀ k u) s₁ s₂ R K t a τ cuts
    (z₀ 0).grid (z₀ 0).coupling k i (z₀ i) I J T ∧
    Expanded t a d₀ k i (z₀ i) (u.rows i) (u.scalar i) J

def Description (s₁ s₂ : Scale l m₁ H₁) (R K t a d₀ τ : ℝ) (cuts : ℕ → ℝ)
    (k : ℤ) (L₀ T₀ C₂ C₃ : ℝ) (n : ℕ) (z₀ : ℕ → Level) (W : ∀ i, Sub (z₀ i) (z₀ (i+1))) :=
  ∃ u : Ledger z₀, u.W = W ∧ u.Balanced s₂ t L₀ T₀ n ∧
    Priced u s₂.disk.data.pos t C₂ C₃ n ∧
    Axial.Sharp l u C₂ C₃ n ∧
    ∀ i ≤ n, Seen s₁ s₂ R K t a d₀ τ cuts k i u

include geo in
theorem describe_three (init : Initial k t d₀) :
    ∃ a, 0 < a ∧ a < d₀ ∧ ∀ {n : ℕ} {z₀ : ℕ → Level}
      {W : ∀ i, Sub (z₀ i) (z₀ (i+1))} {L₀ T₀ C₂ C₃ : ℝ} {cuts : ℕ → ℝ},
      Prefix l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n z₀ →
      (∀ i < n, cuts i ≤ a * scaleHigh s₂) →
      Paid s₁ s₂ R K t b d₀ τ cuts k n L₀ T₀ C₂ C₃ z₀ W →
      Description s₁ s₂ R K t a d₀ τ cuts k L₀ T₀ C₂ C₃ n z₀ W := by
  obtain ⟨a,p,q,ab,f⟩ := extend_three geo init
  refine ⟨a,p,q,?_⟩
  rintro n z W₁ L₁ T₀ C₂ C₃ cuts past cap ⟨u,hW,j,low,sharp,step⟩
  let test := Recorded t a d₀ k u
  have prove (i : ℕ) (hi : i ≤ n) : Reports test t d₀ k i (z i) (u.rows i) (u.scalar i) :=
    fun _ x => ⟨u.rows i,rfl,f (past.2.1 _ hi) x⟩
  have follow (i : ℕ) (hi : i ≤ n) :
      Realizes test s₁ s₂ R K t b d₀ τ cuts (z 0).grid (z 0).coupling k i (z i)
        (u.rows i) (u.scalar i) := by
    have tag := prove i hi
    induction i with
    | zero =>
      rw [u.initial] at tag ⊢
      exact start_triple init past.1 cuts tag
    | succ i ih =>
      have h₁ := Nat.le_of_succ_le hi
      rw [u.step] at tag ⊢
      exact step i hi _ _ (fun m => (j.1 i h₁ m).1.1) (j.2 i hi).2 (ih h₁ (prove i h₁)) tag
  refine ⟨u,hW,j,low,sharp,fun i hi => ?_⟩
  obtain ⟨I,J,T,o,hj⟩ := follow i hi
  obtain ⟨T₀,r₀⟩ := o.lower p ab (fun r g => cap r (lt_of_lt_of_le g hi))
  exact ⟨I,J,T₀,r₀,f (past.2.1 _ hi) hj⟩

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
