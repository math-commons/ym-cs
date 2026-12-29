import PairedSupply
/-! A common convention for zero, one and two determinants. -/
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
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence Retained
namespace Combined
variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {k j : ℤ} {c : ℂ} {C₁ T₀ L₀ : ℝ} {T₁ : Parameters}
  {N : YMCS.AnalyticHistory.Family (fine l M)}
  {G₁ G₂ G₀ : JointSource l M}
variable {J : Field (fine l M) → ℂ}
    {F₁ F₂ F₀ : JointSource l M} {D' : Domain (fine l M)}

def detPair {M : Shape} (k j : ℤ) (U : Field M) := determinant k U * determinant j U

lemma det_zero {M : Shape} (U : Field M) : determinant 0 U = 1 := by
  simp [determinant]

lemma pair_nz (M : Shape) (k j : ℤ) :
    ∀ᶠ U in 𝓝 (1:Field M), detPair k j U ≠ 0 := by
  filter_upwards [regular_at_one M k,regular_at_one M j] with U a b
  exact mul_ne_zero a b

def GermPair {M : Shape} (A : Field M → ℝ) (J : Field M → ℂ)
    (k j : ℤ) (c : ℂ) (t : ℝ) (N : YMCS.AnalyticHistory.Family M) :=
  ∀ᶠ U in 𝓝 (1 : Field M), J U =
    c * Complex.exp (-(A U:ℂ) + sumAt N (Link.angular (t/2) U)) * detPair k j U

def model {M : Shape} (A : Field M → ℝ) (k : ℤ) (c : ℂ) (t : ℝ)
    (N : YMCS.AnalyticHistory.Family M) (U : Field M) :=
  c * Complex.exp (-(A U:ℂ) + sumAt N (Link.angular (t/2) U)) * determinant k U

lemma signed_model : DensityGerm A (model A k c t N) k c t N :=
  Eventually.of_forall fun _ => rfl

lemma GermPair.identity (a : GermPair A J k j c t N) :
    ∀ᶠ U in 𝓝 (1:Field (fine l M)), J U * model A 0 1 t N U =
      model A k c t N U * model A j 1 t N U := by
  filter_upwards [a] with U g
  simp only [model,g,detPair,det_zero]
  ring

theorem GermPair.symmetric (a : GermPair A J k j c t N)
    (sol : Solved τ (fine l M) β C A) (e : Slice.Admitted J) (pos : c ≠ 0) :
    ∃ D, TotalSymmetry D t N := by
  obtain ⟨s,p,r⟩ := (Slice.data sol).2.2.2
  let m (U : Field (fine l M)) := Complex.exp (sumAt N (Link.angular (t/2) U))
  let w (U : Field (fine l M)) := c * Complex.exp (-(A U:ℂ)) * detPair k j U
  have h : ∀ᶠ U in 𝓝 (1:Field (fine l M)), Small s U ∧ w U ≠ 0 ∧ J U = w U * m U := by
    filter_upwards [a,pair_nz _ k j,near_small p] with U v b u
    refine ⟨u,mul_ne_zero (mul_ne_zero pos (Complex.exp_ne_zero _)) b,?_⟩
    rw [v,Complex.exp_add]
    unfold w m
    ring
  refine ⟨⟨_,h⟩,?_⟩
  rintro _ _ ⟨_,_,g,U,h₁,h₂,rfl,rfl⟩
  have d : w (rotate g U) = w U := by
    simp only [w,detPair,r U g h₁.1 h₂.1,determinant_rotated]
  apply mul_left_cancel₀ h₁.2.1
  exact (congrArg (· * m (rotate g U)) d.symm).trans
    (h₂.2.2.symm.trans ((e.inv g U).trans h₁.2.2))

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
