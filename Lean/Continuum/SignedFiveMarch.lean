import SignedFiveScaleNoise
import CloverShellBlockGridShift
/-! A repeated core history with its true running inverse coupling. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {o : ℕ+} {v ρ t : ℝ} {R d : ℕ}
variable {x y z : Site N} {U V : Field N} {W : Field M}

variable {H : Comparison.Test N} {Y : Site N → Comparison.Test N}
variable {E : Finset (Site N)} {B : ℝ}

variable {A : Site M → Comparison.Test M} {D : Finset (Site M)}
variable {g : Comparison.Test M} {i : Site M}

open MarkFlow
variable {q : Mesh 1} {s K c τ : ℝ} {j n w : ℕ}
variable {T : Field (Cells.fine o M) → ℂ} {z₀ : ℂ} {P : Cut o M}

open Torus.Bridge
variable {f : Site N → Probe} {S : Finset (Site N)}

variable {C : Channel q.sides M}

def stageB (o : ℕ+) (q : Mesh 1) (d : ℕ) := cooling (o^d) q

inductive March (o : ℕ+) (τ : ℝ) (q : Mesh 1) :
    ℕ → {M : Shape} → Channel q.sides M → Prop where
  | start : March o τ q 0 .stay
  | next {d : ℕ} {M : Shape} {C : Channel q.sides (Cells.fine o M)}
      (h : March o τ q d C) (p : 0 ≤ stageB o q (d+1) / τ) :
      March o τ q (d+1) (.step C (coreCut o M (stageB o q (d+1))) p)

lemma count_drop (o : ℕ+) (M : Shape) : Forest.count M ≤ Forest.count (Cells.fine o M) := by
  rw [Forest.count_dilation]
  have g : (1:ℝ) ≤ o.val := by exact_mod_cast o.pos
  exact le_mul_of_one_le_left (by unfold Forest.count; positivity) (one_le_pow₀ g)

lemma March.count (h : March o τ q d C) :
    Forest.count M ≤ Forest.count q.sides := by
  induction h with
  | start => exact le_rfl
  | next _ _ ih => exact (count_drop _ _).trans ih

lemma scale_positive (o : ℕ+) (q : Mesh 1) (d : ℕ) (p : 0 < τ) :
    0 ≤ stageB o q d / τ :=
  (div_pos (div_pos (beta_pos q) (by positivity)) p).le

lemma stage_step (o : ℕ+) (q : Mesh 1) (d : ℕ) :
    o.val * stageB o q (d+1) = stageB o q d := by
  simp only [stageB,cooling,pow_succ,PNat.mul_coe,Nat.cast_mul]
  have a := o.pos
  field_simp

end YMCS.Marked.Shell.LocalPhase
end
