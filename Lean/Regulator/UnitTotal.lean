import UnitTotals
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

variable {W : Shape → ℂ} {i : LawIndex} {j₀ : ℕ}

variable {cen : ℝ → ℕ → LawIndex → ℂ}
open Torus.ObservationGrid (SurfaceBound)
open Torus.Bridge.Chart (area)
open YMCS.Torus.ShortTrace
variable {R : ℝ} {Qhist : ℝ → ℕ → Shape → ℂ}
variable {Q₀ : Shape → ℂ} {f₀ : Shape → ℝ}

variable {δ₁ B₀ : ℝ}

variable {j₁ L : ℝ}
def reconstructed (R F : ℝ) (E : ℝ → Table → Table) (Q : Shape → ℂ) (M : Shape) :=
  siteFactor R F Q ^ volumeNat M * (tableValue R F E Q M:ℂ)

def Recovered (p : Setup l τ k) (γ D R L j₁ : ℝ) (cen : ℝ → ℕ → LawIndex → ℂ) :=
  ∃ (E : ℝ → Table → Table) (η : ℝ), 0 < η ∧ ∀ᶠ F in atTop, ∀ n W, Reads R F (exp (-(j₁*F))) (centerAt l k cen F n) (excess l k F n) W →
    ∀ M, confined R L F M →
    ∀ J, ReadAt p γ D M F n J →
      Adjacent (exp (-(η*F)))
        (removed l k F n J * reconstructed R F E W M) 1

theorem ReadingRange.reconstruct (h : ReadingRange l k Qhist R j₁ cen)
    (q : CommonScalar p γ D σ T₀ cen) (a : 0 < R)
    (v : 0 < j₁) (s : SurfaceBound k) (u : 0 < L) (t : 0 < σ) :
    Recovered p γ D R L j₁ cen := by
  obtain ⟨δ,E,d,z⟩ := h.extrapolate a v s u
  obtain ⟨η,e,x⟩ := three_losses (mul_pos t a) v d L
  refine ⟨E,η,e,?_⟩
  filter_upwards [x,h,z,height t a T₀,eventually_ge_atTop p.B] with F l₀ b y w f n W h₀ M m J j
  have g := zero_lt_one.trans_le (p.large.trans f)
  obtain ⟨a₁,a₂,_⟩ := w _ le_rfl
  have h₁ := (q _ f n .signed).normal g a₁
    (a₂.trans (exp_le_exp.mpr (by linarith only [mul_pos t (mul_pos a g)]))) j
    (show SideFloor 1 (R*F) M from fun i => by rw [one_mul]; exact (m i).1)
  have h₂ := (b.2 n).2.noisy (b.2 n).1 b.1 h₀
  have h₃ := y n W h₀ M m
  rw [← cast_vol] at h₃
  have o := h₂.recover h₁ h₃
  rw [cast_vol,← mul_assoc σ R F] at o
  exact o.weaken (l₀ M (m.size a g))

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
