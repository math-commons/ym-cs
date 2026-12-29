import SmallerOrbits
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


variable {a : ℝ}

def Expansion (t a d₀ : ℝ) (k : ℤ) (n : ℕ) (v : Level)
    (x : YMCS.AnalyticHistory.Family v.grid) (J : Laws v.grid) :=
  PatchLive J.a t d₀ ∧ ∃ c : ℂ, c ≠ 0 ∧
      ∀ u, ‖u‖ ≤ a → J.a (expPoint t u) =
        c * Complex.exp (-(candidate n t v.coupling v.action v.rows (expPoint t u):ℂ) +
          sumAt x u) * determinant k (expPoint t u)

/-- At each earlier step insist on the *same* classical level
and the *same* correction as in this one sequence of coefficient updates. -/
def WithRows (t a d₀ : ℝ) (k : ℤ) (z : ℕ → Level)
    (x : ∀ i, YMCS.AnalyticHistory.Family (z i).grid) : RecordTest :=
  fun i v J => ∃ y : YMCS.AnalyticHistory.Family v.grid,
    (⟨v,y⟩ : Σ w : Level, YMCS.AnalyticHistory.Family w.grid) = ⟨z i,x i⟩ ∧
    Expansion t a d₀ k i v y J

def Described (test : RecordTest) (s₁ s₂ : Scale l m₁ H₁) (R K t a d₀ τ : ℝ)
    (cuts : ℕ → ℝ) (N : Shape) (β₀ : ℝ) (k : ℤ) (n : ℕ) (v : Level)
    (x : YMCS.AnalyticHistory.Family v.grid) :=
  ∃ I J T, RecordedRun test s₁ s₂ R K t a τ cuts N β₀ k n v I J T ∧
    Expansion t a d₀ k n v x J

include geo in
theorem common_description :
    ∃ a, 0 < a ∧ a < d₀ ∧ a ≤ b ∧ ∀ {n v},
      Level.reached l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n v →
      ∀ {x} {J : Laws v.grid}, PatchLive J.a t d₀ →
      ∀ {c}, c ≠ 0 → DensityGerm v.action J.a k c t x →
        Expansion t a d₀ k n v x J := by
  obtain ⟨s,L,w,m,H,W,q,d,c,_,_,_⟩ := geo.cores
  have p := lt_min geo.pos (div_pos c.width geo.gate.pos)
  have k₁ := (half_lt_self p).trans_le (min_le_left _ _)
  refine ⟨_,half_pos p,k₁,k₁.le.trans geo.width,?_⟩
  rintro n v old x J j x₀ k g
  refine ⟨j,x₀,k,fun u hu => ?_⟩
  have hb := (Schur.history (tower_properties (Slice.data (Route.ends _ _ old).1).2.1).1).1
  exact density_on_patch geo.gate geo.pos (geo.width.trans_lt geo.upper) c.width hb
    (c.disk old) g j geo.start (hu.trans_lt (half_lt_self p))

end
end YMCS.Torus.Vacuum.Slice.Continuation
