import UnitOrigin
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

variable {α β δ ζ : ℂ} {S h : ℝ}

def Adjacent (A : ℝ) (α β : ℂ) := ∃ w : ℂ, ‖w‖ ≤ A ∧ α = β*Complex.exp w

lemma Adjacent.weaken (e : Adjacent A α β) (a : A ≤ B) : Adjacent B α β := by
  obtain ⟨w,g,u⟩ := e
  exact ⟨w,g.trans a,u⟩

lemma Adjacent.rev (e : Adjacent A α β) : Adjacent A β α := by
  obtain ⟨w,g,u⟩ := e
  exact ⟨-w,by rwa [norm_neg],by rw [u,mul_assoc,← Complex.exp_add]; simp⟩

lemma Adjacent.trans (e : Adjacent A α β) (a : Adjacent B β δ) :
    Adjacent (A+B) α δ := by
  obtain ⟨w,g,u⟩ := e
  obtain ⟨v,d,r⟩ := a
  exact ⟨w+v,(norm_add_le ..).trans (add_le_add g d),by
    rw [u,r,Complex.exp_add]; ring⟩

lemma Adjacent.quot (e : Adjacent A α β) (a : Adjacent B δ ζ) :
    Adjacent (A+B) (α/δ) (β/ζ) := by
  obtain ⟨w,g,u⟩ := e
  obtain ⟨v,d,r⟩ := a
  exact ⟨w-v,(norm_sub_le ..).trans (add_le_add g d),by
    rw [u,r,Complex.exp_sub,mul_div_mul_comm]⟩

lemma Adjacent.power (e : Adjacent A α β) (n : ℕ) :
    Adjacent (n*A) (α^n) (β^n) := by
  obtain ⟨w,g,u⟩ := e
  refine ⟨n*w,?_,by rw [u,mul_pow,Complex.exp_nat_mul]⟩
  rw [norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left g (by positivity)

lemma Adjacent.live (e : Adjacent A α β) (h : α ≠ 0) : β ≠ 0 := by
  obtain ⟨w,_,u⟩ := e
  exact fun b => h (by rw [u,b,zero_mul])

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
