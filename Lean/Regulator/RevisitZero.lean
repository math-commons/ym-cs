import LossTerms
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

def Accessible (W : YMCS.AnalyticHistory.Map M N) (t : ℝ) :=
  ∀ D, ∃ E, Tracks D E (t/2) W

lemma paired_itself (p : 0 < t) (E : Domain M) :
    ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), Related E (t/2) u u := by
  filter_upwards [(exp_tends M t) E.near,angular_inverse p,Propagation.boxes]
    with u h r s
  have e : rotate (fun _ => 1) (expPoint t u) = expPoint t u := by
    ext
    simp [rotate]
  exact ⟨s,s,fun _ => 1,_,h,by rw [e]; exact h,by rw [e,r],r.symm⟩

lemma Accessible.read {W : YMCS.AnalyticHistory.Map M N} (c : Accessible W t) (p : 0 < t)
    {P : (AngleSlot M → ℝ) → Prop} (a : ∀ᶠ v in 𝓝 0, P v) :
    ∀ᶠ u in 𝓝 (0 : AngleSlot N → ℝ), ∃ v, ReadsPoint W u v ∧ P v := by
  let D : Domain M := ⟨_,(angle_tends (half_pos p)).eventually a⟩
  obtain ⟨E,h⟩ := c D
  filter_upwards [paired_itself p E] with u y
  obtain ⟨v,w,⟨hv,_,g,U,_,z,r,_⟩,f,_⟩ := h u u y
  exact ⟨v,⟨y.1,hv,f⟩,r.symm ▸ (show P (Link.angular (t/2) (rotate g U)) from z)⟩

lemma Accessible.fixes {W : YMCS.AnalyticHistory.Map M N} (c : Accessible W t) (p : 0 < t) :
    ReadsPoint W 0 0 := by
  have one : ∀ᶠ v in 𝓝 (0 : AngleSlot M → ℝ), True := Eventually.of_forall fun _ => trivial
  obtain ⟨v,h,_⟩ := (c.read p one).self_of_nhds
  have e : v = 0 := by
    by_contra neg
    have q := (c.read p (eventually_ne_nhds (Ne.symm neg))).self_of_nhds
    obtain ⟨w,f,b⟩ := q
    apply b
    funext i
    exact Complex.ofReal_injective ((f.2.2 i).symm.trans (h.2.2 i))
  exact e ▸ h

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
