import PhysicalCongruence
import ActualCenter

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

abbrev geo (l : ℕ+) (M : Shape) (hr : 0 ≤ r) :=
  SpatialCost.actual loc (rawMark l M) hr

variable {p₀ q₀ : ℝ}

def spin {T : Type} [Zero T] [Neg T] (z : Axis → T) : Matrix Axis Axis T :=
  !![0, z 2, -z 1; -z 2, 0, z 0; z 1, -z 0, 0]

def tile (z : Axis → OutputSeries M) (a b : Axis) := spin z a b + z a * z b

def adjust (Y : Displacement l M) : SeriesMat l M :=
  Matrix.of fun i j => if i.1 = j.1 then tile (fun a => Y (i.1,a)) i.2 j.2 else 0

lemma tile_eval (v : Value (AngleSlot M →₀ ℕ)) {z : Axis → OutputSeries M}
    {b : Axis → ℝ} (t : ∀ j, evaluate v (z j) = (b j : ℂ)) (c d : Axis) :
    (if c = d then 1 else 0 : ℂ) + evaluate v (tile z c d) = ↑(RawFrame.B b c d) := by
  fin_cases c <;> fin_cases d <;> simp [tile,spin,RawFrame.B,t]

lemma adjust_eval (v : Value (AngleSlot M →₀ ℕ)) {y : Space2 l M}
    (t : ∀ j : Slot l M, evaluate v (Y j) = (y j.1 j.2 : ℂ)) :
    1 + Jacobian.read v (adjust Y) = mat (frame y) := by
  ext i j : 2
  simp only [Matrix.add_apply,Matrix.one_apply,Jacobian.read,Matrix.map_apply,adjust,
    Matrix.of_apply,mat,frame_coefficient]
  rcases i with ⟨i,c⟩
  rcases j with ⟨j,d⟩
  by_cases a : i = j
  · subst j
    simp only [if_true,Prod.mk.injEq,true_and]
    exact tile_eval v (b := (y i).ofLp) (fun k => t (i,k)) c d
  simp [a]

lemma spin_price (z : Axis → OutputSeries M) (w : Weight (AngleSlot M →₀ ℕ))
    (a : ∀ i, cost w (z i) ≤ p₀) (c d : Axis) :
    cost w (spin z c d) ≤ if c = d then 0 else p₀ := by
  fin_cases c <;> fin_cases d <;> simp [spin,Ward.Path.neg,zeroCost,a]

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
