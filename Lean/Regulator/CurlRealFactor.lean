import CurlTransverse
import UniformMetric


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


namespace Smoothing

namespace MatrixData

open YMCS.AnalyticHistory.Powers
namespace Frequency

open Schur.Window YMCS.FourierMinimum Axial
variable (x : Site (fine l M)) (y : Site M) (i j a k b : Axis)
    (p : Mode (fine l M)) (q : Mode M)
variable (o₁ : Schur.Orbit τ (fine l M) β C) (hl : 2 ≤ l.val) (ht : 0 < τ)

def legWeight (l : ℕ+) (τ : ℝ) (C : Schur.Cov (fine l M)) (p : Mode (fine l M)) (i j a : Axis) :=
  let q := foldMode l M p
  Schur.k p i * ((C p j:ℂ) * conj (Cells.symbol l M p j)) *
    ((FourierMinimum.face (Schur.h (Schur.step l M τ C) q) (Schur.k q) a j:ℂ) * conj (Schur.k q a))

def blockWeight (l : ℕ+) (τ : ℝ) (C : Schur.Cov (fine l M)) (p : Mode (fine l M))
    (i j a b : Axis) :=
  (if b = j then legWeight l τ C p i j a else 0) -
  (if b = i then legWeight l τ C p j i a else 0)

def realFaces (l : ℕ+) (τ : ℝ) (C : Schur.Cov (fine l M)) (x : Site (fine l M))
    (i j a b : Axis) (q : Mode M) :=
  ∑ p ∈ Cells.fiber l q, p (residuePhase l x) * blockWeight l τ C p i j a b

lemma factorization (C : Schur.Cov (fine l M)) (τ : ℝ) :
    amplitude l τ C x i j a = outputAt (realFaces l τ C x i j) a := by
  funext q
  simp only [amplitude,outputAt,realFaces,sum_mul,blockWeight]
  simp only [mul_sub,sub_mul,sum_sub_distrib,mul_ite,ite_mul,zero_mul,mul_zero]
  have h (u v : Axis) :
      ∑ z, ∑ b, ∑ p ∈ Cells.fiber l q,
        (if b = v then p (residuePhase l x) * legWeight l τ C p u v z *
          wedge (Schur.k q) (Schur.Window.unit a) z b else 0) =
      ∑ p ∈ Cells.fiber l q, p (residuePhase l x) *
        (Schur.k p u * ((C p v:ℂ) * (conj (Cells.symbol l M p v) *
          mat (Schur.step l M τ C) (foldMode l M p) v a))) := by
    rw [sum_comm]
    rw [sum_eq_single v]
    swap
    · intro b _ e
      simp [e]
    swap
    · simp
    simp only [if_true]
    rw [sum_comm]
    refine sum_congr rfl fun p hp => ?_
    rw [mat]
    simp only [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    simp only [legWeight,(mem_filter.mp hp).2]
    ring
  rw [h i j,h j i]
  simp only [modeRow,wedge,mul_sub,sum_sub_distrib]

end Frequency
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
