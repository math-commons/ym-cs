import UnitAbsorb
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

def Across (p : Setup l τ k) (γ D σ T₀ F : ℝ) (n : ℕ) (i : LawIndex) (z : ℂ) :=
  z ≠ 0 ∧ ∀ T ≥ T₀, F ≤ exp (2*σ*T) → ∀ {M : Shape} {J : Laws M},
    ReadAt p γ D M F n J → SideFloor 1 T M →
    Adjacent (Forest.count M*exp (-(σ*T))) (component J i 1) (z ^ volumeNat M)

def CommonScalar (p : Setup l τ k) (γ D σ T₀ : ℝ) (z : ℝ → ℕ → LawIndex → ℂ) :=
  ∀ F, p.B ≤ F → ∀ n i, Across p γ D σ T₀ F n i (z F n i)

theorem exact_centers (hl : 16 ≤ l.val) (ht : 0 < τ)
    (w : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    (d : Along p (p.dataAt γ D)) :
    ∃ σ T₀ z, 0 < σ ∧ CommonScalar p γ D σ T₀ z := by
  obtain ⟨σ,T₀,u,r⟩ := plain_window hl ht w
  obtain ⟨T₁,a⟩ := unit_absorb u T₀
  have c (F : ℝ) (n : ℕ) (i : LawIndex) :
      ∃ z : ℂ, p.B ≤ F → Across p γ D (σ/8) T₁ F n i z := by
    by_cases f : p.B ≤ F
    · obtain ⟨β,e,m⟩ := r.single d f u w n i
      refine ⟨β,fun _ => ⟨e,?_⟩⟩
      intro T h v M J x y
      rw [show 2*(σ/8)*T = σ*T/4 by ring] at v
      obtain ⟨t,b,l⟩ := a _ h F v
      have j : SideFloor 1 ⌊T⌋₊ M := fun i =>
        (mul_le_mul_of_nonneg_left (Nat.floor_le l) zero_le_one).trans (y i)
      rw [show σ/8*T = σ*T/8 by ring]
      exact (m _ t x j).weaken (mul_le_mul_of_nonneg_left b (Forest.count_pos M).le)
    exact ⟨0,fun i => (f i).elim⟩
  choose z v using c
  exact ⟨σ/8,T₁,z,by positivity,fun F f n i => v F n i f⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
