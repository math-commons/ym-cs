import ForwardGerm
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


theorem AtCore.size (c : AtCore B P Q E q m H r D)
    (e : P =ᶠ[𝓝 1] A) (a : ScoreRows.Chart (rebase B e) hr σ b t X)
    (p : 0 < σ*b) (w : 0 < t) {s v u : ℝ} (k : σ*b/2 < u)
    (inside : ∀ {x : Space M}, ‖x‖ < v → Small q (lift x))
    (out : ∀ {x : Space (fine l M)}, ‖x‖ < u → Small s (lift x))
    (j : 0 < v) {V : Field M}
    (g : ‖Vacuum.coord V‖ < min v (σ*b*t)) (y₀ : lift (Vacuum.coord V) = V) :
    Small s (E.center V) := by
  let f := fun x => rawPoint (continued X (σ*b) t x)
  have z := mul_pos p w
  have n (x : Space M) (d : ‖x‖ < min v (σ*b*t)) : FieldAt f x :=
    fun i k l => (raw_regular _ i k l).comp x
      (continued_regular (X := X) x z (d.trans_le (min_le_right _ _)))
  have u₀ := c.agrees (lt_min j z) (fun t => inside (t.trans_le (min_le_left _ _)))
    n (raw_agrees e a z) g
  rw [y₀] at u₀
  rw [u₀]
  exact out (size_extended a p w (g.trans_le (min_le_right _ _)) k)

/-- The analytic radius for identifying the raw center is independent
of the number of free links, the coupling and the choice of core. -/
theorem raw_size (l : ℕ+) {τ t b v s : ℝ} (qt : 0 < q) (st : 0 < s)
    (p : 0 < t) (a : 0 < b) (f : 0 < v) (hr : 0 ≤ r) :
    ∃ w : ℝ, 0 < w ∧ ∀ {M : Shape} {β : ℝ}
      {A P : Field (fine l M) → ℝ} {Q : Field M → ℝ} {B : Branch l M β τ A}
      {E : Branch l M β τ P} {m H r₀ D : ℝ}, AtCore B P Q E q m H r₀ D →
      ∀ e : P =ᶠ[𝓝 1] A, Charts (rebase B e) hr b t v →
      ∀ V : Field M, Small w V → Small s (E.center V) := by
  obtain ⟨u,i,out⟩ := to_link st
  obtain ⟨d,j,inside⟩ := to_link qt
  let σ := min v (u/b)
  have pos : 0 < σ := by unfold σ; positivity
  have k : σ*b/2 < u := by
    have : σ*b ≤ u := (le_div_iff₀ a).mp (min_le_right _ _)
    linarith
  obtain ⟨w,y,g⟩ := from_link (lt_min j (mul_pos (mul_pos pos a) p))
  refine ⟨w,y,?_⟩
  intro M β A P Q B E m H r₀ D c e h V b₁
  obtain ⟨X,z⟩ := h σ pos (min_le_left _ _)
  exact c.size e z (mul_pos pos a) p k inside out j (g b₁).1 (g b₁).2.1

end
end YMCS.Torus.Vacuum.Slice.Continuation
