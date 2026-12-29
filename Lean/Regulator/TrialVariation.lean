import TrialSecond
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

lemma vector_single (j : Slot l M) :
    vector (Pi.single j (1:ℝ)) = pulse j.1 j.2 := by
  ext i k
  have g := congrFun (insert_pulse j) (Sum.inl (i,k))
  change _ = pulse j.1 j.2 i k
  change pulse j.1 j.2 i k = _ at g
  rw [g]
  change (Pi.single j 1 : Slot l M → ℝ) (i,k) = _
  by_cases a : (i,k) = j
  · rw [a]; simp
  simp [a]

lemma vector_bump (j : Slot l M) (s : ℝ) :
    vector (bump x j s) = vector x + s • pulse j.1 j.2 := by
  rw [← vector_single]
  rfl

lemma gradient (j : Slot l M) :
    HasDerivAt (fun s => quadratic W η (bump x j s))
      (η^2 * W.op (vector x) j.1 j.2) 0 := by
  let z := pulse j.1 j.2
  let X := vector x
  have f (s : ℝ) : quadratic W η (bump x j s) =
      η^2/2 * (inner ℝ (W.op X) X + s^2 * inner ℝ (W.op z) z +
        2 * (s*inner ℝ (W.op X) z)) := by
    rw [quadratic,vector_bump,HighForm.expand W.symm,map_smul,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_right]
    dsimp [X,z]
    ring
  simp_rw [f]
  have d := hasDerivAt_id' (0:ℝ)
  have e := (((((d.fun_pow 2).mul_const (inner ℝ (W.op z) z)).const_add
    (inner ℝ (W.op X) X)).add ((d.mul_const (inner ℝ (W.op X) z)).const_mul 2)).const_mul
    (η^2/2))
  refine e.congr_deriv ?_
  simp [X,z,test_axis]
  ring

end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
