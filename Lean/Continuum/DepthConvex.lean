import DepthOne
import DepthCircle
import TwinOrbit
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open Smoothing.MatrixData RootGauge YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ} {J J' : Laws M} {X X' : CoreRows M}
open YMCS.OutputRow
open TwoFields.Coarse (trimRows highPrice)
open Metric
variable {S S' : YMCS.AnalyticHistory.Map (fine l M) M}
    {g g' : Change l M} {x y : YMCS.AnalyticHistory.Family M}
    {a b₁ u₁ : YMCS.AnalyticHistory.Family (fine l M)} {m : ℕ}
    {R L ε δ η B₀ : ℝ}

def capValue (p : Setup l τ k) (x : YMCS.AnalyticHistory.Family M) :
    C(AngleBox M p.c, ℂ) :=
  ⟨fun u => sumAt x u.val,continuous_finsetSum _ fun i _ => cube_series p (x i)⟩

lemma cap_add (p : Setup l τ k) (x y : YMCS.AnalyticHistory.Family M) :
    capValue p (x+y) = capValue p x + capValue p y := by
  ext u
  have hu := unit_box (u.property.trans (smaller p).le)
  change sumAt _ _ = sumAt x u.val + sumAt y u.val
  simp only [sumAt,Pi.add_apply,← Scalar.read _ _ hu,map_add,sum_add_distrib]

lemma cap_sub (p : Setup l τ k) (x y : YMCS.AnalyticHistory.Family M) :
    capValue p (x-y) = capValue p x - capValue p y := by
  ext u
  have hu := unit_box (u.property.trans (smaller p).le)
  change sumAt _ _ = sumAt x u.val - sumAt y u.val
  simp only [sumAt,Pi.sub_apply,← Scalar.read _ _ hu,map_sub,sum_sub_distrib]

lemma cap_smul (p : Setup l τ k) (c : ℂ) (x : YMCS.AnalyticHistory.Family M) :
    capValue p (c • x) = c • capValue p x := by
  ext u
  change sumAt _ _ = c * sumAt x u.val
  simp only [sumAt,Pi.smul_apply,complex_value,mul_sum]

def attainable (p : Setup l τ k) (M : Shape) (K : ℝ) : Set C(AngleBox M p.c,ℂ) :=
  {f | ∃ x, Live p K x ∧ capValue p x = f}

lemma attainable_convex (p : Setup l τ k) (M : Shape) (K : ℝ) :
    Convex ℝ (attainable p M K) := by
  rintro _ ⟨x,h,rfl⟩ _ ⟨y,j,rfl⟩ a b ha hb eq
  have m := (h.smul a).add (j.smul b)
  rw [Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,
    ← add_mul,eq,one_mul] at m
  refine ⟨_,m,?_⟩
  rw [cap_add,cap_smul,cap_smul]
  ext u
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,Complex.coe_smul]

lemma cap_circle (p : Setup l τ k) (M : Shape)
    (f : ℂ → C(AngleBox M p.c,ℂ)) (s : 1 < R) (k : 0 ≤ K)
    (c : ContinuousOn f (sphere 0 R))
    (d : ∀ u, DiffContOnCl ℂ (fun z => f z u) (ball 0 R))
    (h : ∀ z ∈ sphere (0:ℂ) R, f z ∈ attainable p M K) (e : 0 < ε) :
    ∃ x, Live p (K/(R-1)) x ∧ ∀ u, ‖f 1 u - f 0 u - sumAt x u.val‖ ≤ ε := by
  letI := angle_space p M
  have g : ∀ z ∈ sphere (0:ℂ) R, (z-1)⁻¹ • f z ∈ attainable p M (K/(R-1)) := by
    intro z hz
    obtain ⟨x,b,y⟩ := h z hz
    refine ⟨_,(b.smul (z-1)⁻¹).weaken ?_,by rw [cap_smul,y]⟩
    rw [norm_inv,inv_mul_eq_div]
    exact div_le_div_of_nonneg_left k (sub_pos.mpr s) (far_one hz)
  obtain ⟨_,⟨x,w,rfl⟩,v⟩ := circle_difference s (attainable_convex _ _ _) c d g e
  exact ⟨x,w,v⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
