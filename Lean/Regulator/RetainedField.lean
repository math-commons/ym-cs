import HessianHistories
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

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}

namespace Retained
open Conversion YMCS.Ward
variable {s₀ : ℝ} (hs : 0 ≤ s₀)

def crossing (l : ℕ+) (M : Shape) (e : Site (fine l M) × Axis) :=
  crosses (residue l M e.1) e.2

def down (l : ℕ+) (M : Shape) (e : Site (fine l M) × Axis) :=
  (parent l M e.1,e.2)

def spread (l : ℕ+) (V : Field M) : Field (fine l M) :=
  fun e => if crossing l M e then V (down l M e) else 1

theorem parent_crossing (x : Site (fine l M)) (i : Axis) :
    parent l M (Torus.step x i) =
      if crossing l M (x,i) then Torus.step (parent l M x) i else parent l M x := by
  have e := congrArg (parent l M) (corners (l := l) (M := M) x i)
  rw [parent_start,jump] at e
  unfold crossing
  dsimp only
  split at e
  next h =>
    rw [TreeQuotient.length,← aligned,parent_start] at e
    rw [if_pos h]
    exact e
  next h =>
    simp only [TreeQuotient.offset,List.map_nil,List.sum_nil,add_zero,parent_start] at e
    rw [if_neg h]
    exact e

theorem spread_covariant (V : Field M) (g : Frames M) :
    spread l (rotate g V) = rotate (Slice.expand l M g) (spread l V) := by
  funext ⟨x,i⟩
  simp only [spread,rotate,Slice.expand,Function.comp_apply,down,parent_crossing]
  split <;> simp_all

lemma origin : spread l (1 : Field M) = 1 := by
  funext i
  simp [spread]
end Retained
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
