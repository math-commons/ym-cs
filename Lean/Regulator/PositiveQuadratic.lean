import PositiveSupport
import CubicSum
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

/-- The linear term vanishes only after summing over sites. -/
lemma quadratic_ray {I : Type} {f : ℝ → ℝ} {Q : ℝ} {w : I → ℝ} {U : Series I}
    (h : ∀ i, |w i| ≤ 1)
    (q : Tendsto (fun z : ℝ => 2*f z/z^2) (𝓝[≠] 0) (𝓝 Q)) (a : f 0 = 0)
    (r : ∀ z : ℝ, |z| ≤ 1 → ray w U z = (f z : ℂ))
    {z : ℝ} (p : |z| ≤ 1) : |f z| ≤ z^2*‖U‖ := by
  have o : ray w U 0 = 0 := by rw [r _ (by simp),a,Complex.ofReal_zero]
  have g : Tendsto (fun z : ℝ => 2*(f z-f 0)/z^2) (𝓝[≠] 0) (𝓝 Q) := by
    simpa only [a,sub_zero] using q
  have zero := (YMCS.Degrees.identify f Q (ray w (degreePart 1 U) 1)
    (ray w (degreePart 2 U) 1) (fun x => ray w (fromDegree 3 U) x) g
    (YMCS.Degrees.vanish w h U) (by
      intro x hx
      rw [← r _ hx,← r 0 (by simp),polynomial w h U hx])).1
  have e := r z p
  rw [beginning w h U p,split_ray w h U 1 p,part_ray,o,zero,mul_zero,zero_add,zero_add] at e
  have b := ray_bound w h U 2 p
  rwa [e,Complex.norm_real,Real.norm_eq_abs,sq_abs] at b

lemma paid_ray {hs : 0 ≤ r} {G : Dens M} (cost : pays hs K G) :
    ‖∑ i, G i‖ ≤ K * Forest.count M := by
  refine (norm_sum_le _ _).trans ?_
  have f : ∀ i, ‖G i‖ ≤ K := fun i => (boundNorm _ _).trans (cost i)
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm,Forest.count] using
    (sum_le_sum (s := univ) fun i _ => f i)

end Combined

end
end YMCS.Torus.Vacuum.Slice.Continuation
