import SaturatedWindow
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
variable {B : Branch l M β τ A} {r₁ : ℝ} {hr : 0 ≤ r₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}
variable (gate : Gate t) (cover : Covers t q d) (core : AtCore B P Q E q m H r D)
  (hu : ‖u‖ < d) (rep : ReadsCenter B t Y)

variable {μ ν θ : ℝ} (pr : P =ᶠ[𝓝 1] A) (spec : Spectral B t μ Λ ν θ hr Z)


open Comparison.Window

structure Returns (E : Branch l M β τ P) (D₁ : Comparison.Window l M) (t b ε δ : ℝ) : Prop where
  forms : ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ b → Nonempty (CoreForm E t u)
  low : ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ b → Reenters t b (E.center (expPoint t u))
  cut : ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ b → ∀ W : CoreForm E t u,
    Comparison.Identifies D₁ W ε (δ/ε) ∧
      ∀ X ∈ balls l M (δ/ε), Reenters t b (Comparison.displaced W ε X)

structure Safety (l : ℕ+) (m H r D q δ : ℝ) : Prop where
  valid : ∀ {M : Shape} {β τ ε : ℝ} {P : Field (fine l M) → ℝ}
    {E : Branch l M β τ P}, Kinetic E m H q r D → 0 < ε →
    ∀ U, Small q U → ∀ W : Form (Slice.bare l M τ (normalizedAction β P) U (E.center U)),
      Comparison.safe W ε (δ/ε)

theorem safe_high (l : ℕ+) (hm : 0 < m) (hh : 0 < H) (hr : 0 < r) (D q : ℝ) :
    ∃ u, 0 < u ∧ ∀ δ, 0 < δ → δ ≤ u → Safety l m H r D q δ := by
  obtain ⟨y,f,e,v,g⟩ := choose_root l hm hh hr (abs_nonneg D)
  refine ⟨1/f,by positivity,?_⟩
  intro δ p b
  constructor
  intro N β τ ε P E k a U h W X x i
  exact (bounded_offset (g (positive_moment k) U h W) e a p.le x i).trans
    (by rw [mul_comm]; exact (le_div_iff₀ v).mp b)

include gate cover core pr spec rep in
theorem closed_domains (hm : 0 < m) (hh : 0 < H) (hb : b < d)
    (c : PositiveChart Λ θ Z V) (k : Preserves Y V L t z)
    (f : Safety l m H r D q δ) (a : 0 < z) (e : 0 < ε) (y : 0 < b) (h : δ ≤ b*z) :
    ∃ D₁ : Comparison.Window l M, Returns E D₁ t b ε δ := by
  have small {u : AngleSlot M → ℝ} (w : ‖u‖ ≤ b) := cover.2.2 (w.trans_lt hb)
  have s (U) (v : U ∈ patch M t b) : Small q U ∧ Comparison.Location E U := by
    obtain ⟨u,w,rfl⟩ := v
    have n := small (u := u) (by simpa using w)
    exact ⟨n,core.kinetic.localAt _ n⟩
  obtain ⟨D₁,eq⟩ := Comparison.actual_domain E (exp_compact M t b) s
    core.kinetic.matched hm hh ε (δ/ε)
  refine ⟨D₁,?_,fun _ j => stays_low gate cover core hb j rep k,?_⟩
  · intro u j
    obtain ⟨W,_⟩ := (core.kinetic.matched.2.2.1 _ (small j)).2
    exact ⟨W⟩
  intro u j W
  exact ⟨eq _ ⟨u,by simpa using j,rfl⟩ W (f.valid core.kinetic e _ (small j) W),
    fun _ m₀ => stays_high gate cover core pr spec hb j rep k c W a e y h m₀⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
