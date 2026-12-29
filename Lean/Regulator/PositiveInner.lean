import PositiveCoordinates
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

open Real
variable {C₀ : Schur.Cov M} {A₁ P₁ : Field M → ℝ}

lemma scale_vector {V : Field M} {w : ℝ} (py : 0 < y) (pw : 0 < w)
    (b : ∀ i, |unpack (Vacuum.coord V) i| ≤ w) :
    ∃ u : AngleSlot M → ℝ, Propagation.Box u ∧
      atField y ((w/y) • u) = Vacuum.coord V := by
  refine ⟨w⁻¹ • unpack (Vacuum.coord V),fun j => ?_,?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr pw)]
    exact (inv_mul_le_iff₀ pw).mpr (by simpa using b j)
  rw [atField,map_smul,map_smul,assemble_unpack,smul_smul,smul_smul]
  rw [show y * (w/y) * w⁻¹ = 1 by field_simp,one_smul]

theorem proxy_inner {hs : 0 ≤ r} (old : Solved τ M β C₀ A₁) (w : Proxy hs K y β A₁ P₁)
    (p : 0 < β) (j : β⁻¹ ≤ 1/2) (py : 0 < y) (k : 4/√β ≤ y)
    {V : Field M} (f : ∀ e, defect (V e) ≤ β⁻¹) (atV : lift (Vacuum.coord V) = V) :
    |P₁ V| ≤ ((4/y)^2*K) * Forest.count M := by
  obtain ⟨u,g,e⟩ := scale_vector py (by positivity : 0 < 4/√β) (coord_bound p j f)
  have m : |4/√β/y| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact (div_le_one py).mpr k
  have a := proxy_ray old w g m
  rw [e,atV,normalizedAction,abs_div,abs_of_pos p,div_le_iff₀ p] at a
  refine a.trans_eq ?_
  rw [div_pow,div_pow,Real.sq_sqrt p.le,div_pow]
  field_simp

lemma inner_scales (s y : ℝ) (p : 0 < s) (hy : 0 < y) :
    ∀ᶠ B : ℝ in atTop, 0 < B ∧ B⁻¹ ≤ 1/2 ∧ 2/√B < s ∧ 4/√B ≤ y := by
  have v (k : ℝ) : Tendsto (fun B => k/√B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  exact (eventually_gt_atTop 0).and ((tendsto_inv_atTop_zero.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
      (((v 2).eventually (gt_mem_nhds p)).and ((v 4).eventually (ge_mem_nhds hy))))

end Combined

end
end YMCS.Torus.Vacuum.Slice.Continuation
