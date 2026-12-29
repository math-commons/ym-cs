import CapReduction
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

variable {z₀ : ℕ → Level} {book : Ledger z₀} {C₂ C₃ a : ℝ}
  {i j₀ : ℕ} {I₁ J₁ : Laws v.grid} {T' : Profile v.grid}

variable {bgt : Comparison.Budget}

variable {c : ℝ}

open Forest.Fold (roomier)
variable {test : RecordTest} {m₀ : ℕ}

variable {H₀ t₃ T₃ : ℝ}
open Forest.Fold (weights amplitude surcharge)

variable {p₀ : Comparison.Budget} {D₃ B₀ F₀ : ℝ}

open Forest (ph ph_mul ph_positive norm_ph ph_log ph_exp align aligned direction Sector)
open scoped ComplexOrder
variable {S₀ γ : ℝ}


/-- At fixed terminal grid the two pointwise envelopes can be replaced
by a single tail test on the retained positive pair. Its exponent and the
normalization constant are fixed before the last coupling and depth. -/
def CapIteration (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  ∃ (s₁ s₂ : Scale l 1 1) (R K t a b c r d ε L T C₂ C₃ : ℝ),
    0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 < t ∧ a < d ∧ d < 1 ∧
    Reserve t a b c r s₂ ε ∧
    ∀ P : ℝ, ∀ᶠ j : ℕ in atTop, ∀ M : Shape, Forest.Fold.roomier M j →
    Forest.count M ≤ P*(j:ℝ)^3 →
    ∃ S H d₁ : ℝ, 0 < S ∧ 0 < H ∧ 0 < d₁ ∧
    ∀ d₃ t₃ T₃ : ℝ, 0 < d₃ → 0 < t₃ → 0 ≤ T₃ →
    ∀ᶠ β : ℝ in atTop, 0 < β ∧ (Real.sqrt β)⁻¹ ≤ ε ∧
    ∀ n : ℕ, ∃ (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))),
      (z n).grid = M ∧ (z n).coupling = β ∧
      (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
      let run := fun cuts =>
        CoreAt s₁ s₂ R K t a b c r d τ L T C₂ C₃ k n z W cuts H d₁ d₃ t₃ T₃ (1/8) S
      (∀ cuts, Propagation.Assembly.Moving.Sequence.Cut ε n z cuts → run cuts) ∧
      (∀ δ, (Real.sqrt β)⁻¹ ≤ δ → δ ≤ ε → run (fun _ => δ)) ∧
      ∀ B, 1 ≤ B → B*(Real.sqrt β)⁻¹ ≤ ε →
      let cuts := fun i => B * temperature (z (i+1))
      (∀ i < n, cuts i / temperature (z (i+1)) = B) ∧ run cuts

theorem cap_iteration (hl : 2 ≤ l.val) (w : EnergyIteration l τ k) :
    CapIteration l τ k := by
  obtain ⟨s₁,s₂,R,K,t,a,b,c,r,d,ε,L,T,C₂,C₃,p₂,p₃,ht,ad,hd,res,all⟩ := w
  refine ⟨s₁,s₂,R,K,t,a,b,c,r,d,ε,L,T,C₂,C₃,p₂,p₃,ht,ad,hd,res,fun P => ?_⟩
  filter_upwards [ready_shape P C₃ T r t s₂.disk.data.pos] with j u
  intro M wide count
  obtain ⟨p,w⟩ := u M wide count
  obtain ⟨S,cap,_⟩ := make_cap k zero_lt_one wide w
  obtain ⟨H,hh,h₁⟩ := log_prices M k cap
  obtain ⟨K₁,h₂⟩ := bound_energy M (Forest.Fold.responseCost C₃ r (t/2) s₂.r) (1/8)
  obtain ⟨d₁,dd,s,e⟩ := cap_constants (H+1) K₁
  refine ⟨S,H+1,d₁,cap.low,by positivity,dd,?_⟩
  intro d₃ t₃ T₃ f g q
  have x := tune_cap M hl f g q (Forest.Fold.price_nn p₃ r (t/2) s₂.disk.data.pos)
    (cost_pos l p₂ p₃).le (by norm_num : (0:ℝ) ≤ 1/8) s e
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
      ready cuts := core_at p₃ hl res (ad.trans hd).le ad cap p pay stop h₁ h₂ z₀ z₁ r₀
  exact ⟨fun cuts h => use (run.1 cuts h),fun δ w e => use (run.2.1 δ w e),
    fun B b m => ⟨(run.2.2 B b m).1,use (run.2.2 B b m).2⟩⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
