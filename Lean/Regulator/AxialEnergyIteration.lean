import AxialEnergyRun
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

/-- The level precedes the common chart and costs. There is a single
choice of classical history for all allowed nested physical cuts. -/
def EnergyIteration (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  ∃ (s₁ s₂ : Scale l 1 1) (R K t a b c r d ε L T C₂ C₃ : ℝ),
    0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 < t ∧ a < d ∧ d < 1 ∧
    Reserve t a b c r s₂ ε ∧
    ∀ (n : ℕ) (M : Shape) (β : ℝ), 0 < β → (Real.sqrt β)⁻¹ ≤ ε →
    ∃ (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))),
      (z n).grid = M ∧ (z n).coupling = β ∧
      (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
      let run := EnergyRun s₁ s₂ R K t a b c r d τ L T C₂ C₃ k n z W
      (∀ cuts, Propagation.Assembly.Moving.Sequence.Cut ε n z cuts → run cuts) ∧
      (∀ δ, (Real.sqrt β)⁻¹ ≤ δ → δ ≤ ε → run (fun _ => δ)) ∧
      ∀ B, 1 ≤ B → B*(Real.sqrt β)⁻¹ ≤ ε →
      let cuts := fun i => B * temperature (z (i+1))
      (∀ i < n, cuts i / temperature (z (i+1)) = B) ∧ run cuts

theorem energy_iteration (data : TripleIteration l τ k) : EnergyIteration l τ k := by
  obtain ⟨s₁,s₂,R,K,t,a,d,q,ε,L,T,C₂,C₃,p₂,p₃,ht,ha,ad,hd,_,he,_,all⟩ := data
  obtain ⟨b,c,r,ε',le,res⟩ := reserve s₂ ht ha he
  refine ⟨s₁,s₂,R,K,t,a,b,c,r,d,ε',L,T,C₂,C₃,p₂,p₃,ht,ad,hd,res,?_⟩
  intro n M β h low
  obtain ⟨z,W,z₀,z₁,e,triple⟩ := all n M β h (low.trans le)
  have prev (i) (hi : i ≤ n) : β ≤ (z i).coupling := by
    rw [e i hi]
    exact le_mul_of_one_le_right h.le (one_le_pow₀ (by exact_mod_cast l.property))
  have p (i) (hi : i ≤ n) := h.trans_le (prev i hi)
  have temp (i) (hi : i ≤ n) : temperature (z i) ≤ (Real.sqrt β)⁻¹ :=
    (inv_le_inv₀ (Real.sqrt_pos.mpr (p i hi)) (Real.sqrt_pos.mpr h)).mpr
      (Real.sqrt_le_sqrt (prev i hi))
  refine ⟨z,W,z₀,z₁,e,?_⟩
  intro run
  have use (cuts) (ok : Propagation.Assembly.Moving.Sequence.Cut ε' n z cuts) : run cuts :=
    energy_run res ad hd p₃ p (triple.1 cuts (fun j a => ⟨(ok j a).1,(ok j a).2.trans le⟩)) ok
  refine ⟨use,fun δ lo hi => use _ (fun j hj => ⟨(temp _ hj).trans lo,hi⟩),?_⟩
  intro B hb lim cut
  refine ⟨(triple.2.2 B hb (lim.trans le)).1,use _ ?_⟩
  intro i hi
  exact ⟨le_mul_of_one_le_left (inv_nonneg.mpr (Real.sqrt_nonneg _)) hb,
    (mul_le_mul_of_nonneg_left (temp _ hi) (zero_le_one.trans hb)).trans lim⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
