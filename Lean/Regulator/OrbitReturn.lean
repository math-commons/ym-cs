import OrbitClose
import TwinTransfer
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

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

def periodicCap (p : Setup l τ k) (γ D F : ℝ) (n : ℕ) (M : Shape) :=
  glue p (weightAt (repeatedLog p γ D F n M))

def periodicZ (p : Setup l τ k) (γ D F : ℝ) (n : ℕ) (M : Shape) :=
  ∫ U, periodicCap p γ D F n M U ∂prior M

lemma CoherentAt.well_defined (z : CoherentAt p γ D σ T₀ F n)
    (m : SectionOn p M) :
    Measurable (periodicCap p γ D F n M) ∧
    ∀ {U}, Forest.flat p.r₀ U → ∀ {u}, Presents p U u →
      periodicCap p γ D F n M U = weightAt (repeatedLog p γ D F n M) u := by
  have g := z.1 M
  have i : Agrees p (weightAt (repeatedLog p γ D F n M)) :=
    fun {_} _ {_ _} v w => g.2.2.1 _ _ _ v w
  have h : Continuous (weightAt (repeatedLog p γ D F n M)) :=
    (g.1.const_mul (Forest.count M:ℂ)).cexp
  exact ⟨Agrees.measurable i m h,fun e _ k => Agrees.value i e k⟩

lemma CoherentAt.restore (z : CoherentAt p γ D σ T₀ F n)
    (h : Anchor p J (anchoredLog p J))
    (m : SectionOn p M) (p₀ : 0 < F) (t : 0 ≤ a)
    (r : Nearest p J (weightAt (repeatedLog p γ D F n M)) a)
    (w : ‖1 - removed l k F n J*reducedZ p J‖ ≤ x)
    (c : relativeMass l k M F n J.mass ≤ y) :
    Integrable (periodicCap p γ D F n M) (prior M) ∧
      ‖1 - removed l k F n J*periodicZ p γ D F n M‖ ≤ x+a*y := by
  obtain ⟨g,u⟩ := r.integral m t (z.well_defined m).1
  refine ⟨g,?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub 1 (removed l k F n J*reducedZ p J) _).trans
    (add_le_add w ?_)
  rw [← mul_sub,norm_mul,norm_sub_rev]
  apply le_trans (mul_le_mul_of_nonneg_left u (norm_nonneg _))
  rw [pay_ratio p₀ h.2.2.1]
  exact mul_le_mul_of_nonneg_left c t

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
