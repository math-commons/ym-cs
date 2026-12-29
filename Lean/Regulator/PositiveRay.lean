import PositiveQuadratic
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


open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {a : ℝ} {w₀ : ℕ} {G : Dens (fine l M)} {F : Dens M} {z₀ : ℕ → Level}

variable {C₀ : Schur.Cov M} {A₁ P₁ : Field M → ℝ}

lemma proxy_second {hs : 0 ≤ r} (old : Solved τ M β C₀ A₁) (w : Proxy hs K y β A₁ P₁)
    (u : AngleSlot M → ℝ) :
    ∃ v : ℝ, Tendsto (fun z : ℝ => 2 *
      normalizedAction β P₁ (lift (atField y (z • u))) / z^2) (𝓝[≠] 0) (𝓝 v) := by
  let X := atField y u
  have k := lift_jet (x := fun t : ℝ => t • X) (zero_smul _ X) (ray_linear X)
  have z := ((tower_properties (data old).2.1).2.2.2 _ _ k).div_const β
  refine ⟨_,z.congr' ?_⟩
  filter_upwards [((identity_limit k).eventually w.germ).filter_mono nhdsWithin_le_nhds]
    with t h
  have eq : atField y (t • u) = t • X := by rw [atField,map_smul,smul_comm]; rfl
  simp only [normalizedAction,eq,h]
  ring

theorem proxy_ray {hs : 0 ≤ r} (old : Solved τ M β C₀ A₁) (w : Proxy hs K y β A₁ P₁)
    (hu : Propagation.Box u) {z : ℝ} (p : |z| ≤ 1) :
    |normalizedAction β P₁ (lift (atField y (z • u)))| ≤ z^2 * (K * Forest.count M) := by
  obtain ⟨v,g⟩ := proxy_second old w u
  obtain ⟨G,c,k⟩ := w.disk
  have a₀ := w.germ.eq_of_nhds.trans (tower_properties (data old).2.1).2.2.1
  let f (x : ℝ) := normalizedAction β P₁ (lift (atField y (x • u)))
  have z₀ : f 0 = 0 := by simp [f,normalizedAction,atField,lift_zero,a₀]
  have j (x : ℝ) (hx : |x| ≤ 1) : ray u (∑ i, G i) x = (f x : ℂ) := by
    have q := YMCS.Degrees.inside u hu hx
    rw [on_ray _ _ _ q,map_sum]
    have t := k _ q
    simp only [SeriesGradient.total,eval_eq _ _ q] at t
    exact t
  exact (quadratic_ray hu g z₀ j p).trans (mul_le_mul_of_nonneg_left (paid_ray c) (sq_nonneg _))

end Combined

end
end YMCS.Torus.Vacuum.Slice.Continuation
