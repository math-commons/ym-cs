import IntegralDisk
import RemainderRadius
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

variable (geo : Geometry s₁ s₂ τ h D K R D₀ δ₀ J₀ ρ t b d₀ y k)
    (ht : 0 < τ) (hl : 2 ≤ l.val) (upper : 0 < Λ)
    (ds : Conversion.Disk t J₀) (ang : J₀*t ≤ 1) (lo : 0 ≤ θ)
    (eq : s₂.r = s₁.r) (rate : s₂.r ≤ r)
    (dr : s₁.r ≤ r*(1/l.val)) (budget : BudgetAt s₁ r D R D₂ t)
    (grid : Grid l s₁.disk.data.pos t k L₀) (p : 0 ≤ T₀)
open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {a C₁ : ℝ} {w₀ : ℕ}


/-- A single physical link domain and coefficient disk through every
successive integration. Only the three classical tests remain as hypotheses
besides the choice of dilation and positive blocking parameter. -/
theorem three_physical_inputs (ht : 0 < τ) (p : 0 ≤ D) :
    ∃ L₀ L : ℝ, 1 ≤ L₀ ∧
    ∀ l : ℕ+, L < l.val →
      (∃ μ, 0 < μ ∧ FaceTest l τ μ D) →
      Uniform l τ 3 → Uniform l τ 4 → IntegralDisk l τ L₀ := by
  obtain ⟨γ,Z,a,b,links⟩ := Axial.uniform_links ht p
  obtain ⟨L,d⟩ := Criterion.unbounded Z b
  let L₀ := max 1 (max Z D)
  have j : 1 ≤ L₀ := le_max_left _ _
  refine ⟨L₀,max 1 (max L (L₀^4)),j,?_⟩
  rintro l m ⟨μ,q,e⟩ cubic quartic
  obtain ⟨j₁,t⟩ := max_lt_iff.mp m
  obtain ⟨j₂,j₃⟩ := max_lt_iff.mp t
  have hl : 2 ≤ l.val := by
    have : 1 < l.val := by exact_mod_cast j₁
    omega
  have o := lt_min a q
  have g : FaceTest l τ (min γ μ) D := Criterion.face_cut (min_le_right γ μ) e
  have s : Smooth l τ (min γ μ) (Z/l.val) := links hl o (min_le_left _ _) g
  have k : Z/l.val ≤ L₀ * YMCS.Ward.Path.ratio l := by
    rw [YMCS.Ward.Path.ratio,div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((le_max_left Z D).trans (le_max_right _ _)) (by positivity)
  have f : FaceTest l τ (min γ μ) L₀ := face_grow g ((le_max_right Z D).trans (le_max_right 1 _))
  exact integral_disk hl ht ⟨j,j₃⟩ (selected_disk hl ht o (d l j₂) s f k cubic quartic)

theorem physical_frequencies {s₀ B₀ : ℝ} (ht : 0 < τ)
    (p₀ : 0 < s₀) (q₀ : s₀ ≤ 1) (v₀ : 0 ≤ B₀) :
    ∃ L₀ L : ℝ, 1 ≤ L₀ ∧
    ∀ l : ℕ+, L < l.val → Frequency.Estimate l τ s₀ B₀ →
      Uniform l τ 3 → Uniform l τ 4 → IntegralDisk l τ L₀ := by
  obtain ⟨L₀,L,b,t⟩ := three_physical_inputs ht (Frequency.price_nn p₀ v₀)
  refine ⟨L₀,L,b,?_⟩
  intro l e h
  exact t l e ⟨_,half_pos (Frequency.decay_pos p₀),Frequency.face_test p₀ q₀ v₀ ht h⟩

theorem physical_remainders {s T : ℝ} (ht : 0 < τ) (hs : 0 < s) (hT : 0 < T) :
    ∃ L₀ L : ℝ, 1 ≤ L₀ ∧
    ∀ l : ℕ+, L < l.val → Frequency.RemainderTest l τ s T →
      Uniform l τ 3 → Uniform l τ 4 → IntegralDisk l τ L₀ := by
  obtain ⟨r,D,p,g,h,w⟩ := Frequency.from_remainders hs hT ht
  obtain ⟨L₀,L,e,f⟩ := physical_frequencies ht p g h.le
  refine ⟨L₀,max L 1,e,?_⟩
  intro l a b
  obtain ⟨u,v⟩ := max_lt_iff.mp a
  have : 1 < l.val := by exact_mod_cast v
  exact f l u (w l (by omega) b)

end
end YMCS.Torus.Vacuum.Slice.Continuation
