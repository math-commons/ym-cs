import RestingFeed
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

variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {p : I}
variable {f : I → AngleSlot M → ℝ} {g : I → Slot l M → ℝ}
  {J : Field (fine l M) → ℂ}
variable {G : JointSource l M}

variable {k : ℤ} {c : ℂ} {U : Field (fine l M)} {W : Field M}
    {O : Op l M} {S : YMCS.AnalyticHistory.Map (fine l M) M}
    {N : YMCS.AnalyticHistory.Family (fine l M)}


variable {s₁ s₂ : Scale l m H} {R : ℝ} {G₁ : JointSource l M}
    {D' : Domain (fine l M)}


def TotalSymmetry {M : Shape} (D : Domain M) (t : ℝ) (N : YMCS.AnalyticHistory.Family M) :=
  ∀ u v, Related D (t/2) u v → Complex.exp (sumAt N u) = Complex.exp (sumAt N v)

theorem total_symmetry (sol : Solved τ (fine l M) β C A)
    (e : Slice.Admitted J) (inc : DensityGerm A J k c t N) (pos : c ≠ 0) :
    ∃ D, TotalSymmetry D t N := by
  obtain ⟨s,p,r⟩ := (Slice.data sol).2.2.2
  let m (U : Field (fine l M)) :=
    Complex.exp (sumAt N (YMCS.Ward.Link.angular (t/2) U))
  let w (U : Field (fine l M)) :=
    c * Complex.exp (-(A U:ℂ)) * determinant k U
  have h : ∀ᶠ U in 𝓝 (1:Field (fine l M)), Small s U ∧ w U ≠ 0 ∧ J U = w U * m U := by
    filter_upwards [inc,regular_at_one _ k,near_small p] with U v b a
    refine ⟨a,mul_ne_zero (mul_ne_zero pos (Complex.exp_ne_zero _)) b,?_⟩
    rw [v,Complex.exp_add]
    unfold w m
    ring
  refine ⟨⟨_,h⟩,?_⟩
  rintro _ _ ⟨_,_,g,U,h₁,h₂,rfl,rfl⟩
  have d : w (rotate g U) = w U := by
    simp only [w,r U g h₁.1 h₂.1,determinant_rotated]
  apply mul_left_cancel₀ h₁.2.1
  exact (congrArg (· * m (rotate g U)) d.symm).trans
    (h₂.2.2.symm.trans ((e.inv g U).trans h₁.2.2))

end
end YMCS.Torus.Vacuum.Slice.Continuation
