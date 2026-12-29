import AxialInherited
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

open YMCS.RootCount YMCS.PhysicalRows

variable {U₁ U₂ : Array l M} {R₁ R₂ R₃ : JointSource l M}
  {T₂ : Parameters}

variable {R₄ : JointSource l M} {F : LawIndex → JointSource l M}

variable {O : Op l M} {N₁ N₂ : YMCS.AnalyticHistory.Family (fine l M)}
  {D' : Domain (fine l M)} {Y₁ : Rows (fine l M)}

lemma even_inserted (old : Solved τ (fine l M) β C A) (a : frameAt B t V O)
    (h : ∀ᶠ x in 𝓝 0, val R₄ 0 x = (q:ℂ) * sumAt N₁ (angle O t z x))
    (v : Invariant D' (t/2) N₁) : even R₄ := by
  intro i
  filter_upwards [(ray (Scalar.basis i)).eventually h,
    (ray (-Scalar.basis i)).eventually h, neighbours old a i D' z] with b e u r
  have m : sumAt N₁ (angle O t z (b • -Scalar.basis i)) =
      sumAt N₁ (angle O t z (b • Scalar.basis i)) :=
    sum_congr rfl fun y _ => v _ _ r y
  rw [m] at u
  exact congrArg Complex.exp (e.trans u.symm)

theorem match_fourth (p : 0 < t) (h : models B O t z k Y₁ F)
    (m : ∀ᶠ x in 𝓝 0, val R₄ 0 x = (q:ℂ) * sumAt N₁ (angle O t z x))
    (d : ∀ u, ‖u‖ < 1 → discrepancy Y₁ u = (sumAt N₁ u).re) :
    balanced F R₄ q := by
  have y := (small_angle O z p).norm.eventually (gt_mem_nhds (by simp : ‖(0:AngleSlot (fine l M) → ℝ)‖ < 1))
  filter_upwards [m,cancel h,y] with x u a b
  rw [a,d _ b,u,Complex.re_ofReal_mul]

theorem insert (p : 0 < t) (old : Solved τ (fine l M) β C A) (a : frameAt B t V O)
    (e : ReadsPoint S 0 0) (lifted : LiftGerm B t (scaleHigh s₂) V L)
    (o : TestedRows s₁ B S V t (scaleHigh s₂) j R K R₁ L) (eq : s₂.r = s₁.r)
    (h : models B O t (scaleHigh s₂) k Y₁ F)
    (w : RealStored s₂.disk.data.pos (t/2) C₁ N₁) (b : |q| * C₁ ≤ D)
    (d : ∀ u, ‖u‖ < 1 → discrepancy Y₁ u = (sumAt N₁ u).re) :
    ∃ G, locked s₂ D G ∧ even G ∧ balanced F G q := by
  obtain ⟨⟨g,z₀,_⟩,D',v⟩ := w
  have nc : 0 ≤ C₁ := (SpatialCost.nonneg _ _).trans (g 0)
  have y := inherited a e lifted o z₀ v q
  exact ⟨_,scale_price (TwoFields.inserted_bounds s₂ _ N₁ L g nc (o.shifted eq)) b,
    even_inserted old a y v,match_fourth p h y d⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
