import SmallAddition
import FirstMass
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

def embed (n : Slot l M →₀ ℕ) : Key l M I :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm (n,0)

lemma split (n : Slot l M →₀ ℕ) :
    TwoFields.high (embed (I := I) n) = n ∧ TwoFields.low (embed (I := I) n) = 0 := by
  unfold TwoFields.high TwoFields.low embed
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl,rfl⟩

lemma inj : Function.Injective (embed (l := l) (M := M) (I := I)) :=
  Function.LeftInverse.injective (fun n => (split n).1 : Function.LeftInverse TwoFields.high _)

def compress (F : AbsoluteSeries.A (Key l M I)) : HighSeries l M :=
  ∑' n, atom n (entry (embed n) F)

lemma read (F : AbsoluteSeries.A (Key l M I)) (n : Slot l M →₀ ℕ) :
    entry n (compress F) = entry (embed n) F :=
  sum_entry _ ((absolute F).1.comp_injective inj) n

lemma footprint (n : Slot l M →₀ ℕ) :
    TwoFields.mark p '' ((embed (I := I) n).support : Set (Slot l M ⊕ I)) =
      markAt l M '' (n.support : Set (Slot l M)) := by
  ext y
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [mem_coe,Finsupp.mem_support_iff] at hi
    rcases i with i|i
    · refine ⟨i,?_,rfl⟩
      rw [mem_coe,Finsupp.mem_support_iff]
      simpa [embed] using hi
    · simp [embed] at hi
  · rintro ⟨i,hi,rfl⟩
    exact ⟨Sum.inl i, by simpa [embed] using hi,rfl⟩

theorem restriction (b : Anchors s p D G) :
    Anchored s D (fun i => compress (G i)) := by
  constructor
  · intro i
    refine le_trans ?_ (b.price i)
    refine Real.tsum_le_of_sum_le
      (fun n => mul_nonneg (SpatialCost.pos _ n) (norm_nonneg _)) ?_
    intro T
    let e : (Slot l M →₀ ℕ) ↪ Key l M I := ⟨embed,inj⟩
    refine le_trans ?_ ((SpatialCost.converges (toll s p i) (G i)).sum_le_tsum
      (T.map e) (fun n _ => mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _)))
    rw [Finset.sum_map]
    apply le_of_eq
    apply sum_congr rfl
    intro n _
    simp only [e, Function.Embedding.coeFn_mk,read,toll,RowSubstitution.w,footprint]
  · intro i n hn
    rw [read]
    apply b.starts
    rwa [(split n).1]
end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
