import AxialGauge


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

def slab := ∑ k ∈ range n, curl A (go x i k) i j
lemma sweep :
    slab x i j n A = part x i n A - part (x+d _ j) i n A + A (go x i n) j - A x j := by
  induction n with
  | zero => simp [slab,part,go]
  | succ n ih =>
    unfold slab part at *
    rw [sum_range_succ,ih,sum_range_succ,sum_range_succ,endAt,curl,
      show go (x+d _ j) i n = go x i n + d _ j by rw [go,go,add_right_comm]]
    abel

def frac := (pos l x i : ℝ)*(l.val:ℝ)⁻¹
lemma frac_bounds : 0 ≤ frac x i ∧ frac x i ≤ 1 := by
  rw [frac,← div_eq_mul_inv]
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast
    (show pos l x i ≤ l.val from (residue l M x i).isLt.le))⟩

def interp (i : Axis) (A : Links (fine l M) (Row M)) : Links (fine l M) (Row M) :=
  fun x j =>
  let y := floorAt l x i
  if j = i then avg y i A else
    (1-frac x i) • A y j + frac x i • A (go y i l.val) j

lemma off_step (e : i ≠ j) : pos l (x+d _ j) i = pos l x i := by
  simpa [go] using off x j i 1 e

lemma beside (e : i ≠ j) :
    turn A (gaugeAt i A) x j = interp i A x j +
      (slab (floorAt l x i) i j (pos l x i) A - frac x i • slab (floorAt l x i) i j l.val A) := by
  have o : floorAt l (x+d _ j) i = floorAt l x i + d _ j := by
    simpa [go] using transverse x i j 1 e
  simp only [turn,gaugeAt,off_step x i j e,o,primitiveAt,avg,smul_smul,interp,if_neg (Ne.symm e),
    sweep,beginAt,frac,sub_smul,one_smul,smul_sub,smul_add]
  abel

end Axial
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
