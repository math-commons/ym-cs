import WholeResponse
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


/-- The center is kept in the identity, so neither continuation nor
the unnormalized integral requires division by a complex density. -/
def moved (J : Field (fine l M) → ℂ) (Y : Displacement l M) (V : SeriesMat l M)
    (t z τ ε : ℝ) (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) :=
  let U := readCenter Y t u
  let F := pushedField Y V t z u x
  let W := expPoint t u
  J F * (Real.exp ((distance l M U W - distance l M F W) / (τ * ε^2)) : ℂ)
    * haarSin (readHigh V t z u x) * restoreHigh z ε x

def Unnormalized (J : Field (fine l M) → ℂ) (Y : Displacement l M)
    (V : SeriesMat l M) (G : JointSource l M) (t z τ ε : ℝ) :=
  ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ᶠ x in 𝓝 (0 : Slot l M → ℝ),
    moved J Y V t z τ ε u x = J (readCenter Y t u) * response G ε u x

variable (a : Preserves Y V L t z) (gate : Gate t) (j : GoodKernel l q)
    (c : Covers t q d) (e : Slice.Admitted J) (n : PatchAnalytic J t d)

include a gate j c e n in
theorem moved_at (v : ContDiffAt ℝ ω f p) (w : ContDiffAt ℝ ω g p)
    (h : ‖f p‖ < d) (k : ‖g p‖ < d) :
    ContDiffAt ℝ ω (fun i => moved J Y V t z τ ε (f i) (g i)) p ∧
    ContDiffAt ℝ ω (fun i => J (readCenter Y t (f i)) * response G ε (f i) (g i)) p := by
  have p₀ : ‖(0 : Slot l M → ℝ)‖ < d := by simpa using c.1
  have y := pushed_at a c.2.1 e n v contDiffAt_const h p₀
  have b := pushed_distance a gate j c v contDiffAt_const h p₀
  simp only [at_rest] at y b
  refine ⟨?_,y.mul (response_at v w (h.trans c.2.1) (k.trans c.2.1))⟩
  have r := (b.sub (pushed_distance a gate j c v w h k)).div_const (τ * ε^2)
  exact (((pushed_at a c.2.1 e n v w h k).mul (Germ.cx r.exp)).mul
    (Germ.cx (haar_at gate v w (h.trans c.2.1)))).mul (Germ.cx (restore_at w))

include a gate j c e n in
theorem whole_source (i : Unnormalized J Y V G t z τ ε)
    (h : ‖u‖ < d) (k : ‖x‖ < d) :
    moved J Y V t z τ ε u x = J (readCenter Y t u) * response G ε u x := by
  refine continue_product (u := moved J Y V t z τ ε)
    (v := fun u x => J (readCenter Y t u) * response G ε u x) c.1 c.1 ?_ i h k
  intro v w hv hw
  exact ⟨(moved_at (G := G) a gate j c e n contDiffAt_const contDiffAt_id hv hw).1,
    (moved_at (τ := τ) a gate j c e n contDiffAt_const contDiffAt_id hv hw).2,
    moved_at a gate j c e n contDiffAt_id contDiffAt_const hv hw⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
