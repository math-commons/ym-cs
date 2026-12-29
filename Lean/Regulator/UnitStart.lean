import UnitGeometric
import UnitExponents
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

def InRange (σ T₀ F : ℝ) (n : ℕ) :=
  T₀ ≤ n ∧ F ≤ exp (σ*n/2) ∧
    scaleCharge σ n ≤ ratioUnit σ ^ n ∧ shiftCharge σ n ≤ ratioUnit σ ^ n

lemma starting {σ : ℝ} (u : 0 < σ) (T₀ F : ℝ) :
    ∃ m : ℕ, ∀ n, m ≤ n → InRange σ T₀ F n := by
  apply eventually_atTop.mp
  have z := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((eventually_ge_atTop T₀).and (eventually_ge_atTop (2*F/σ)))
  filter_upwards [shifts_small u,z] with n h k
  refine ⟨k.1,le_trans ?_ (add_one_le_exp _),h⟩
  linarith only [(div_le_iff₀ u).mp k.2]

def unitCharge (σ : ℝ) (n : ℕ) := ratioUnit σ ^ n * (1+(1-ratioUnit σ)⁻¹)

def UnitCost (σ : ℝ) (j : ℕ) (M : Shape) (α β : ℂ) :=
  Adjacent (Forest.count M * unitCharge σ j) α (β ^ volumeNat M)

theorem PlainWindow.selector (r : PlainWindow p γ D σ T₀)
    (d : Along p (p.dataAt γ D)) (f : p.B ≤ F) (u : 0 < σ)
    (n : ℕ) (i : LawIndex) (v : ∀ M, phaseLaw p γ D F n i M ≠ 0) :
    ∃ β : ℂ, ∀ j : ℕ, (∀ k, j ≤ k → InRange σ T₀ F k) →
      Adjacent (ratioUnit σ ^ j * (1-ratioUnit σ)⁻¹)
        (extract (phaseLaw p γ D F n i) j) β := by
  have a := starting u T₀ F
  have b := Nat.find_spec a
  have e (j) (h : Nat.find a ≤ j) :=
    ((r.exchange (b _ h).1 (b _ h).2.1 d f n i).increment v).weaken (b _ h).2.2.2
  obtain ⟨β,g⟩ := tail_correct _ _ (ratioUnit_pos σ).le (ratioUnit_small u) _ e
  exact ⟨β,fun j w => g j (Nat.find_min' a w)⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
