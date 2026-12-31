import ParityProfileSchur
/-!
# Quadratic accuracy for the full colour field at every scale in the band
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

open Cluster Carry.Linked
variable (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L)
    {P : Cluster.Controls} {v m : ℕ+} {j u w b : ℕ} {a : ℝ}

variable {S r hL}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)

open Bare YMCS.Curvature.Jet.Sparse
variable (q : t.Readings) (i : Fin (A.h.n+1))

lemma symmetric (j k : A.Slot t i) :
    A.discrepancy t q i j k = A.discrepancy t q i k j := by
  have a : probeAt (k,0) (j,0) 1 = probeAt (j,0) (k,0) 1 := by simp [probeAt,add_comm]
  have e : probeAt (k,0) (j,0) (-1) = -probeAt (j,0) (k,0) (-1) := by
    simp [probeAt,← smul_neg]
  have p (X : Modes (t.system i).l (t.system i).M) :
      Flow.estimate (t.system i) (t.chart q i) (-X) = Flow.estimate (t.system i) (t.chart q i) X := by
    simp [Flow.estimate,Flow.evenAngle,YMCS.Curvature.Jet.Sparse.half,add_comm]
  rw [discrepancy,discrepancy,Flow.scalar,Flow.scalar,Flow.law_entry_symm,
    Flow.estimateEntry,Flow.estimateEntry,a,e,p]

variable (Y : Modes (t.system i).l (t.system i).M)

def measured :=
  ∑ j, ∑ c : Axis, ∑ k,
    Y j c * Y k c * Flow.estimateEntry (t.system i) (t.chart q i) (j,0) (k,0)

def energy := ∑ j, ∑ c : Axis, (Y j c)^2

theorem quadratic (hi : i ∈ A.block b) :
    |(t.system i).output *
      (A.measured t q i Y - Flow.law_colourForm (t.system i) (t.chart q i) Y)| ≤
    measurementCost S b * running (L:=L) (separationIndex v l u) g * A.energy t i Y := by
  have r j := A.local_row t q i hi j
  have h j : ∑ k, |A.discrepancy t q i j k| ≤
      measurementCost S b * running (L:=L) (separationIndex v l u) g := by
    refine le_trans (sum_le_sum fun k _ => ?_) (r j)
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp_iff.mpr (mul_nonneg (Slice.rate_pos _).le dist_nonneg))
  have e : (t.system i).output *
      (A.measured t q i Y - Flow.law_colourForm (t.system i) (t.chart q i) Y) =
      ∑ j, ∑ c : Axis, ∑ k, Y j c * Y k c * A.discrepancy t q i j k := by
    simp only [measured,Flow.law_colourForm,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun c _ => sum_congr rfl fun k _ => ?_
    unfold discrepancy
    ring
  rw [e,energy,sum_comm,sum_comm (f:=fun j (c : Axis) => Y j c ^ 2),mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
  exact Profile.schur _ (fun j => Y j c) (A.symmetric t q i) h

#print axioms quadratic
end Aligned
end YMCS.Torus.ParityClover.Grid
end
