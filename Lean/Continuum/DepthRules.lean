import TripleSequence
import DepthUpdate

/-! Strengthening of TripleSequence from the YM3-CS checkout at 3e0e664.
The additional conclusions keep the witnesses for comparing depths. -/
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

variable {z₀ : ℕ → Level} {S₀ W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
  {params : ℕ → Parameters} {c₁ d₁ d₂ : ℝ} {w₀ : ℕ}
  (past : Prefix l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n z₀)
  (links : ∀ i < n, Coupled s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ
    (z₀ i) (z₀ (i+1)) (S₀ i) (W i))
  (cut : ∀ i < n, cuts i ≤ y)
  (sched : Propagation.Assembly.Moving.Sequence.Schedule s₂ (fixedAll s₁ k R K + T₀)
    d₁ n z₀ cuts params)

def TrialPaidStep (s₁ s₂ : Scale l m₁ H₁) (R K t b d₀ τ : ℝ) (cuts : ℕ → ℝ)
    (k : ℤ) (n : ℕ) (L₀ T₀ d₁ : ℝ) {v w : Level} (U' : Sub v w)
    (g : LawIndex → Rule v w) (f : ℝ) :=
  0 < f ∧ (∀ i, Supplies s₂.disk.data.pos (t/2) T₀ L₀ U' (g i)) ∧
    SmallStep s₂.disk.data.pos t T₀ (TwoFields.Coarse.highPrice l d₁ * (temperature w)^2)
      U' g ∧
    Axial.Rate l s₂.disk.data.pos t L₀ T₀ (fixedAll s₁ k R K + T₀)
      (cuts n) d₁ v.coupling w.coupling U' g ∧
    Together s₁ s₂ R K t b d₀ τ cuts k n L₀ T₀ U' g f ∧
    TrialStep s₁ s₂ R K t τ L₀ T₀ (cuts n) (TwoFields.Coarse.highPrice l d₁) k n U' g

include geo ht hl upper ds ang lo eq rate dr budget grid p past links cut sched in
theorem trial_rules :
    ∃ (g : ∀ i, LawIndex → Rule (z₀ i) (z₀ (i+1))) (f : ℕ → ℝ), ∀ i < n,
      TrialPaidStep s₁ s₂ R K t b d₀ τ cuts k i (addAll s₁ r θ C₁ k) T₀ d₁ (W i) (g i) (f i) := by
  have u (i : ℕ) : ∃ (g : LawIndex → Rule (z₀ i) (z₀ (i+1))) (f : ℝ), i < n →
      TrialPaidStep s₁ s₂ R K t b d₀ τ cuts k i (addAll s₁ r θ C₁ k) T₀ d₁ (W i) g f := by
    by_cases a : i < n
    · obtain ⟨z,e,j,du⟩ := sched i a
      obtain ⟨g,f,v⟩ := trial_update geo ht hl upper ds ang lo eq rate dr budget grid p
        (past.2.1 i a.le) (past.2.1 (i+1) a) (links i a) j (j.le.trans (cut i a)) e z
      rw [du,e,j] at v
      exact ⟨g,f,fun _ => v⟩
    exact ⟨fun _ _ => ⟨0,0,0⟩,1,fun k => (a k).elim⟩
  choose g f y using u
  exact ⟨g,f,y⟩

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
