import RealDomain
import PhysicalLogarithm
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

open YMCS.AbsoluteSeries YMCS.Evaluation YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.RootCount YMCS.MeanSeries
open YMCS.Vertices YMCS.OutputRow YMCS.RootSplit
variable {m H τ t β : ℝ} {U : Field (fine l M)} {V : Field M} {k : ℤ}
    (s : Scale l m H) (W : Form (Slice.bare l M τ energy V U))
    (ν : Measure Colour.Triple) [ν.IsAddHaarMeasure]

variable {B : UnitWilson l M τ} {q : ℝ}

lemma norm_energy (N : Shape) :
    normalizedAction 1 (fun U : Field N => 1*energy U) = energy := by
  funext U
  simp [normalizedAction]

lemma initial_match (b : FirstChart s τ B q) :
    Matched B m H q := by
  refine ⟨b.pairs,?_,?_,?_⟩
  · intro V g a d
    rw [Branch.output,Branch.output,b.pairs _ _ a d,charge,charge,equal_distance,
      energy_rotated]
  · intro V a
    obtain ⟨t,W,p,_⟩ := b.local_form V a
    refine ⟨t,?_⟩
    rw [Slice.Controlled,norm_energy]
    exact ⟨W,p⟩
  · intro V g _ _
    rw [norm_energy]
    exact Eventually.of_forall fun X => energy_rotated _ _

/-- The output patch depends on the classical branch. At every point
in it all three quantum laws use the same measurable full-space test. -/
theorem first_windows (ht : 0 < τ) (b : FirstChart s τ B q) :
    ∃ Q ∈ 𝓝 (1:Field M), IsCompact Q ∧ (∀ V ∈ Q, Small q V) ∧
    ∀ t r, ∃ D : Window l M, ∀ V ∈ Q,
      ∀ W : Form (Slice.bare l M τ energy V (B.center V)),
        safe W t r → Identifies D W t r := by
  have a := windows B (Solved.start (τ := τ) (fine l M) one_pos) ht
    (initial_match s b) b.pos s.decay.p s.decay.k
  rw [norm_energy] at a
  exact a

variable {P : Parameters} [LinearOrder (Free l M)]

def accounts (s : Scale l m H) (W : Form (Slice.bare l M τ energy V U))
    (P : Parameters) (k : ℤ) (ν : Measure Colour.Triple) (D : Window l M)
    (F : Field (fine l M) → ℂ) :=
  ∃ G, Displays s W P (price s τ k) F G ∧
    (∀ x, ‖part (assigned s G ν P) x‖ ≤ (P.t/P.u)^2) ∧
    D.cut.applyK (heat τ P.t) F V =
      (common ν W P.t (P.δ/P.t) : ℂ) * F U * Complex.exp (logarithm s G ν P) ∧
    D.cut.applyK (heat τ P.t) F V ≠ 0

theorem accounts_of {D : Window l M} {F : Field (fine l M) → ℂ}
    {G : RootIndex l M → HighSeries l M}
    (j : Identifies D W P.t (P.δ/P.t)) (a : Tuning s (price s τ k) P)
    (h : Displays s W P (price s τ k) F G) (f : Admitted F) :
    accounts s W P k ν D F :=
  ⟨_,h,h.per_link s W ν a,h.actual s W ν a j f,(h.modulus s W ν a j f).1⟩

end
end YMCS.Torus.Vacuum.Comparison
