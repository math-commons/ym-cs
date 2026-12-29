import TripleBounds
import DepthRules
import DepthSelection

/-! Strengthening of TripleBounds from the YM3-CS checkout at 3e0e664.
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

variable (all : EveryWindow l s₁.r R J₀ δ₀ ρ c₁ d₂ w₀)
    (linear : ∀ i ≤ n, ∀ j, ∀ a : j ≤ i, i-j = w₀ →
      YMCS.AnalyticHistory.Tested s₂.disk.data.pos c₁ d₂ (pieceMap S₀ j i a))
    (hi : θ < 1)
    (kn : T₀ = Propagation.Assembly.Moving.Sequence.target l s₂.r w₀ 0
      (addAll s₁ r θ C₁ k))

def TrialPaid (s₁ s₂ : Scale l m₁ H₁) (R K t b d₀ τ : ℝ) (cuts : ℕ → ℝ)
    (k : ℤ) (n h₀ : ℕ) (L₀ T₀ C₂ C₃ : ℝ) (z₀ : ℕ → Level) (W : ∀ i, Sub (z₀ i) (z₀ (i+1))) :=
  ∃ u : Ledger z₀, u.W = W ∧ u.Balanced s₂ t L₀ T₀ n ∧
    Priced u s₂.disk.data.pos t C₂ C₃ n ∧
    Axial.Sharp l u C₂ C₃ n ∧
    Trace s₁ s₂ R K t τ L₀ T₀ C₂ k cuts n h₀ u ∧
    ∀ j < n, Together s₁ s₂ R K t b d₀ τ cuts k j L₀ T₀ (u.W j) (u.g j) (u.f j)

include geo ht hl upper ds ang lo eq rate dr budget grid past links cut sched all linear kn in
theorem trial_bounds (wc : ∀ i < n, cuts i ≤ d₁)
    (d₃ : 0 ≤ controlled s₂ w₀ d₁)
    (large : 1 ≤ Axial.speed (TwoFields.Coarse.highPrice l d₁) (controlled s₂ w₀ d₁) * (z₀ n).coupling) :
    TrialPaid s₁ s₂ R K t b d₀ τ cuts k n w₀ (addAll s₁ r θ C₁ k) T₀
      (TwoFields.Coarse.highPrice l d₁) (controlled s₂ w₀ d₁) z₀ W := by
  have b₀ : 0 ≤ addAll s₁ r θ C₁ k := le_max_left _ _
  have init := all
  rw [← eq] at all
  have u := all _ _ (le_refl 0) b₀
  have p : 0 ≤ T₀ := by
    rw [kn]
    unfold Propagation.Assembly.Moving.Sequence.target
    have d := zero_le_one.trans (exposure_one u.propagation w₀)
    positivity
  have m : 1 ≤ fixedAll s₁ k R K + T₀ := by
    rw [kn]
    have c : 0 ≤ fixedAll s₁ k R K := le_max_left _ _
    have e := exposure_one u.propagation w₀
    unfold Propagation.Assembly.Moving.Sequence.target
    nlinarith [mul_nonneg (zero_le_one.trans e) b₀]
  obtain ⟨g,f,y⟩ := trial_rules geo ht hl upper ds ang lo eq rate dr budget grid p
    past links cut sched
  let u₀ : Ledger z₀ := ⟨W,g,f⟩
  have e := Retained.null_family (t := t) s₂.disk.data.pos (z₀ 0).grid
  subst T₀
  have ok (i) := local_windows (M := fun i => (z₀ i).grid) S₀ W (fun j => g j i) 0
    (fixed_rate h eq links) u linear (half_pos geo.gate.pos).ne' e.1.1 e.2 e.1.2
    (fun j hj => (y j hj).2.1 i)
  have pay : u₀.Balanced s₂ t (addAll s₁ r θ C₁ k)
      (Propagation.Assembly.Moving.Sequence.target l s₂.r w₀ 0 (addAll s₁ r θ C₁ k)) n :=
    ⟨fun j hj i => (ok i).1 j hj,fun j hj => ⟨(y j hj).1,fun i => (ok i).2 j hj⟩⟩
  have cost := priced_schedule eq past links init linear geo.gate.pos pay (show u₀.W = W from rfl)
    (fun i hi => (y i hi).2.2.1)
  have reserve (i) := iterate_reserve (M := fun i => (z₀ i).grid) S₀ W (fun j => g j i) 0
    (fixed_rate h eq links) u linear (half_pos geo.gate.pos).ne' e.1.1 e.2 e.1.2
    (fun j hj => (y j hj).2.1 i)
  have track : Trace s₁ s₂ R K t τ (addAll s₁ r θ C₁ k)
      (Propagation.Assembly.Moving.Sequence.target l s₂.r w₀ 0 (addAll s₁ r θ C₁ k))
      (TwoFields.Coarse.highPrice l d₁) k cuts n w₀ u₀ :=
    ⟨fun j hj => (y j hj).2.2.2.2.2,fun j hj => (y j hj).2.1,
      fun j hj i => reserve i j hj,S₀,_,_,_,u,fixed_rate h eq links,linear⟩
  exact ⟨u₀,rfl,pay,cost,Axial.record m d₃ large (ordered_couplings past).2 wc pay
    (fun i hi => (y i hi).2.2.2.1) cost,track,fun i hi => (y i hi).2.2.2.2.1⟩

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
