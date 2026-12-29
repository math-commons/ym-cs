import InitialPatch
import UniformOrbitRun
import CanonicalPrefixes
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


structure Geometry (s₁ s₂ : Scale l m₁ H₁) (τ : ℝ) (h : 0 < r)
    (D K R D₀ δ₀ J₀ ρ t b d₀ y : ℝ) (k : ℤ) : Prop where
  gate : Gate t
  width : d₀ ≤ b
  pos : 0 < d₀
  upper : b < 1
  small : 0 < y
  cap : y < d₀ * scaleHigh s₂
  start : ∀ {M : Shape} {β : ℝ}, PatchLive (density (N := M) β k) t d₀
  kernel : ∃ q₀, GoodKernel l q₀ ∧ Covers t q₀ d₀
  cores : ∃ s L w m H W q d,
    CommonCore l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t s L w m H W q ∧
    Covers t q d ∧ b < d ∧ ∀ δ, 0 < δ → δ ≤ y → Safety l m H (s/4) W q δ

theorem select_geometry (s₁ s₂ : Scale l m₁ H₁) (k : ℤ)
    (h : 0 < r) (hl : 2 ≤ l.val) (ht : 0 < τ) (tune : Tuned R D₀ K ρ δ₀)
    (gate : Gate t) (D J₀ : ℝ) :
    ∃ b d₀ y, Geometry s₁ s₂ τ h D K R D₀ δ₀ J₀ ρ t b d₀ y k := by
  obtain ⟨s,L,v,m,H,W,q,c⟩ := common_core h s₁.disk.data.pos D J₀ hl ht tune gate.pos
  obtain ⟨d,z⟩ := covers c.pos gate
  obtain ⟨f,p,g⟩ := safe_high l c.lower c.upper (div_pos c.rate (by norm_num : (0:ℝ)<4)) W q
  obtain ⟨q₀,hq₀,e⟩ := kernel_patch l
  obtain ⟨a,j⟩ := covers hq₀ gate
  obtain ⟨x,hx,initial⟩ := start_patch gate k
  let b := d/2
  let w := min b (min a x)
  have pb := half_pos z.1
  have pw : 0 < w := lt_min pb (lt_min j.1 hx)
  have py := mul_pos pw (positive_high s₂)
  refine ⟨b,w,min f (w*scaleHigh s₂/2),gate,min_le_left _ _,pw,
    (half_lt_self z.1).trans z.2.1,lt_min p (half_pos py),
    (min_le_right _ _).trans_lt (half_lt_self py),
    initial ((min_le_right _ _).trans (min_le_right _ _)),?_,
    s,L,v,m,H,W,q,d,c,z,half_lt_self z.1,fun δ u h => g δ u (le_min_iff.mp h).1⟩
  have ha : w ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  exact ⟨q₀,e,pw,ha.trans_lt j.2.1,fun k => j.2.2 (k.trans_le ha)⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
