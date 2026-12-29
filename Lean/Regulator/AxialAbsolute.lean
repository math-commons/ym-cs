import AxialReduction
import AxialWideStop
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

open TwoFields.Coarse (rawHigh highPrice trimRows)

namespace Axial
open TwoFields (Key toll Anchors)
open YMCS.Occurrence (power)
variable {s : Scale l m H} {I : Type} {p : I → Point (fine l M) 1}
  {G : TwoFields.Source l M I}

/-- Absolute mass reduced to positive laws on sufficiently wide reference
tori. The consequent of ReducedAt uses the actual unrestricted signed trace.
Only the terminal shape is held fixed while the last coupling and the
number of integrations vary. -/
def AbsoluteIteration (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  ∃ (s₁ s₂ : Scale l 1 1) (R K t a b c r d ε L T C₂ C₃ : ℝ),
    0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 < t ∧ a < d ∧ d < 1 ∧
    Reserve t a b c r s₂ ε ∧
    ∀ P : ℝ, ∀ᶠ j : ℕ in atTop, ∀ M : Shape, Forest.Fold.roomier M j →
    Forest.count M ≤ P*(j:ℝ)^3 →
    ∀ γ : ℝ, 0 < γ → ∃ S : ℝ, 0 < S ∧ 2*S ≤ γ ∧
    ∀ d₃ t₃ T₃ : ℝ, 0 < d₃ → 0 < t₃ → 0 ≤ T₃ →
    ∀ᶠ β : ℝ in atTop, 0 < β ∧ (Real.sqrt β)⁻¹ ≤ ε ∧
    ∀ n : ℕ, ∃ (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))),
      (z n).grid = M ∧ (z n).coupling = β ∧
      (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
      let run := fun cuts =>
        ReducedAt s₁ s₂ R K t a b c r d τ L T C₂ C₃ k n z W cuts γ d₃ t₃ T₃ (1/8) S
      (∀ cuts, Propagation.Assembly.Moving.Sequence.Cut ε n z cuts → run cuts) ∧
      (∀ δ, (Real.sqrt β)⁻¹ ≤ δ → δ ≤ ε → run (fun _ => δ)) ∧
      ∀ B, 1 ≤ B → B*(Real.sqrt β)⁻¹ ≤ ε →
      let cuts := fun i => B * temperature (z (i+1))
      (∀ i < n, cuts i / temperature (z (i+1)) = B) ∧ run cuts

theorem absolute_iteration (hl : 2 ≤ l.val) (w : EnergyIteration l τ k) :
    AbsoluteIteration l τ k := by
  obtain ⟨s₁,s₂,R,K,t,a,b,c,r,d,ε,L,T,C₂,C₃,p₂,p₃,ht,ad,hd,res,all⟩ := w
  refine ⟨s₁,s₂,R,K,t,a,b,c,r,d,ε,L,T,C₂,C₃,p₂,p₃,ht,ad,hd,res,fun P => ?_⟩
  filter_upwards [ready_shape P C₃ T r t s₂.disk.data.pos] with j u
  intro M wide count γ hγ
  obtain ⟨p,w⟩ := u M wide count
  obtain ⟨S,cap,y⟩ := make_cap k hγ wide w
  refine ⟨S,cap.low,y,?_⟩
  intro d₃ t₃ T₃ f g q
  have x := can_stop M hl f g q (Forest.Fold.price_nn p₃ r (t/2) s₂.disk.data.pos)
    (cost_pos l p₂ p₃).le (by norm_num : (0:ℝ) ≤ 1/8) cap.low
  filter_upwards [x,eventually_ge_atTop (ε⁻¹^2)] with β h hβ
  obtain ⟨p₀,pay,stop⟩ := h
  have e := pay.admissible.low
  have low : (Real.sqrt β)⁻¹ ≤ ε := by
    have z := Real.le_sqrt_of_sq_le hβ
    exact (inv_le_comm₀ (Real.sqrt_pos.mpr e) res.scale).mpr z
  refine ⟨e,low,fun n => ?_⟩
  obtain ⟨z,W,z₀,z₁,k₀,run⟩ := all n M β e low
  refine ⟨z,W,z₀,z₁,k₀,?_⟩
  intro ready
  have use {cuts} (r₀ : EnergyRun s₁ s₂ R K t a b c r d τ L T C₂ C₃ k n z W cuts) :
      ready cuts := reduce_at p₃ hl res (ad.trans hd).le q cap y p pay stop z₀ z₁ r₀
  exact ⟨fun cuts h => use (run.1 cuts h),fun δ w e => use (run.2.1 δ w e),
    fun B b m => ⟨(run.2.2 B b m).1,use (run.2.2 B b m).2⟩⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
