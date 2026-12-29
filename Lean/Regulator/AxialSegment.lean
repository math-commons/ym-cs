import FourEstimates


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

def pos (l : ℕ+) {M : Shape} (x : Site (fine l M)) (i : Axis) :=
  (residue l M x i).val

def floorAt (l : ℕ+) {M : Shape} (x : Site (fine l M)) (i : Axis) :=
  x - pos l x i • d (fine l M) i

def go {M : Shape} (x : Site M) (i : Axis) (n : ℕ) := x + n • d M i

lemma beginAt : go (floorAt l x i) i (pos l x i) = x := sub_add_cancel _ _
lemma endAt {N : Shape} (y : Site N) : go y i (n+1) = go y i n + d N i := by
  rw [go,go,add_smul,one_smul,add_assoc]

lemma off (e : j ≠ i) : pos l (go x i n) j = pos l x j := by
  simp [pos,residue,go,d,e]

lemma other (e : j ≠ i) : pos l (floorAt l x i) j = pos l x j := by
  simp [pos,residue,floorAt,d,e]

lemma transverse (e : i ≠ j) :
    floorAt l (go x j n) i = go (floorAt l x i) j n := by
  rw [floorAt,off x j i n e,floorAt,go,go]
  abel

lemma reduces : pos l (go x i n) i = (pos l x i + n) % l.val := by
  induction n with
  | zero => simpa [go,pos] using (Nat.mod_eq_of_lt (residue l M x i).isLt).symm
  | succ n ih =>
    rw [endAt]
    change (residue l M (go x i n + d _ i) i).val = _
    rw [residue_next]
    simp only [Schur.Estimate.advance,if_true]
    change (pos l (go x i n) i + 1) % l.val = _
    rw [ih,Nat.mod_add_mod,add_assoc]

lemma lower : pos l (floorAt l x i) i = 0 := by
  have z := reduces (floorAt l x i) i (pos l x i)
  rw [beginAt] at z
  have w : pos l (floorAt l x i) i < l.val := (residue l M _ i).isLt
  have p : pos l x i < l.val := (residue l M x i).isLt
  by_cases e : pos l (floorAt l x i) i + pos l x i < l.val
  · rw [Nat.mod_eq_of_lt e] at z
    omega
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at z
  omega

lemma upper : pos l (go (floorAt l x i) i l.val) i = 0 := by rw [reduces,lower,zero_add,Nat.mod_self]

end Axial
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
