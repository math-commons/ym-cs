import WideChart
import CommonResponse

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

open Conversion
variable {a J₀ : ℝ} (ha : 0 < a)

structure TrialSeries (l : ℕ+) (M : Shape) where
  low : Dens M
  quad : Site M → Series (Slot l M)
  rest : Joint l M
  linear : Lift l M
  angled : Lift l M
  η : ℝ

namespace TrialSeries
variable (T : TrialSeries l M)

def pack : Background l M where
  low := T.low
  quad := T.quad
  rest := T.rest
  angled := T.angled
  force := 0
  coefficient := -(4*T.η^2)⁻¹

theorem units (w : 0 < T.η) : 4*T.pack.coefficient*T.η^2 = -1 := by
  change 4*(-(4*T.η^2)⁻¹)*T.η^2 = -1
  field_simp

end TrialSeries

def Tested (B : Branch l M β τ A) (h : 0 < r) (D R D₀ δ b : ℝ) :=
  ∃ (T : TrialSeries l M) (J : (AngleSlot (fine l M) → ℝ) → ℂ),
    0 < T.η ∧ JetOf b β A J ∧ Physical B T.pack T.linear b T.η J ∧
    Bounds T.pack T.linear D h R D₀ δ

def Fits (R D₀ δ σ ρ : ℝ) :=
  0 < σ ∧ 64*σ ≤ 1 ∧ D₀*(64*σ*R) ≤ 1/8 ∧
  0 < ρ ∧ ρ ≤ 1 ∧ R*ρ ≤ δ/2 ∧ 2*(3*R*ρ) ≤ 1/8

theorem Tested.charts (old : Solved τ (fine l M) β C A)
    (hb : 0 < b) (k : Fits R D₀ δ σ ρ)
    (m : Moment (anchor l M) (inverse H) r D)
    (v : Describes ((ρ*σ)*b) β A G) (w : Tested B h D R D₀ δ b) :
    Charts H B G h D R D₀ δ ρ ((ρ*σ)*b) := by
  obtain ⟨T,J,u,j,g,n⟩ := w
  obtain ⟨p,w,t,s,e,a,b₁⟩ := k
  exact charts_from_wide B h T.pack G T.linear H s e p w le_rfl m old hb j g n t a b₁ u (T.units u) v

def Available (l : ℕ+) (τ : ℝ) (h : 0 < r) (D R D₀ δ b : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Solved τ (fine l M) β C A →
    ∃ B : Branch l M β τ A, Solved τ M (β/l.val) (Schur.step l M τ C) B.output ∧
      Tested B h D R D₀ δ b

theorem choose (ht : 0 < τ) (hl : 2 ≤ l.val)
    (hyp : ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
      Solved τ (fine l M) β C A →
      ∀ B : Branch l M β τ A, Tested B h D R D₀ δ b) :
    Available l τ h D R D₀ δ b := by
  intro M β C A old
  obtain ⟨B,i,_⟩ := next_solution old ht hl
  exact ⟨B,i,hyp old B⟩

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
