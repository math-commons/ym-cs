import AxialSegment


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
namespace Axial

variable (x : Site (fine l M)) (i j : Axis) (n : ℕ)
variable (A S : Links (fine l M) (Row M)) (p : Site (fine l M) → Row M)

def part := ∑ k ∈ range n, A (go x i k) i
def avg := ((l.val:ℝ)⁻¹) • part x i l.val A
def primitiveAt := part x i n A - (n:ℝ) • avg x i A
def gaugeAt (i : Axis) (A : Links (fine l M) (Row M)) (x : Site (fine l M)) :=
  primitiveAt (floorAt l x i) i (pos l x i) A

def turn (A : Links (fine l M) (Row M)) (p : Site (fine l M) → Row M) :
    Links (fine l M) (Row M) := fun x i => p x + A x i - p (x+d _ i)

lemma combine : turn (turn A p) (gaugeAt i S) = turn A (p + gaugeAt i S) := by
  funext x i
  simp only [turn,Pi.add_apply]
  abel

lemma same_curl : curl (turn A p) x i j = curl A x i j := by
  unfold curl turn
  rw [add_right_comm x (d _ i) (d _ j)]
  abel

lemma fixed (h : pos l x i = 0) : gaugeAt i A x = 0 := by
  simp [gaugeAt,h,primitiveAt,part]

lemma moves (z : pos l x i = 0) (e : n ≤ l.val) :
    gaugeAt i A (go x i n) = primitiveAt x i n A := by
  have t := reduces x i n
  rw [z,zero_add] at t
  rcases e.eq_or_lt with rfl|u
  · rw [fixed _ _ _ (t.trans (Nat.mod_self _)),primitiveAt,avg,smul_smul,
      mul_inv_cancel₀ (by positivity),one_smul,sub_self]
  rw [Nat.mod_eq_of_lt u] at t
  rw [gaugeAt,floorAt,t,go,add_sub_cancel_right]

lemma normal :
    turn A (gaugeAt i A) x i = avg (floorAt l x i) i A := by
  have h : pos l x i < l.val := (residue l M x i).isLt
  have u := moves (floorAt l x i) i _ A (lower x i) (show pos l x i + 1 ≤ l.val from h)
  rw [endAt,beginAt] at u
  rw [turn,u,gaugeAt,primitiveAt,primitiveAt,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
  unfold part
  rw [sum_range_succ,beginAt]
  abel

end Axial
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
