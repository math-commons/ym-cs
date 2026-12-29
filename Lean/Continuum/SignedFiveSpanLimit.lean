import SignedFiveTraceOutcome
/-! A spatial budget ensuring that the complete pulled measurement lies in a narrow box. -/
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

variable {cap : Mesh 1 → ℕ} {θ : ℝ}

variable {F₀ G₀ : Field (Cells.fine o M) → ℂ}
variable {J : Comparison.Test N} {g₀ : Comparison.Test M}

variable {P₁ P₂ : Field M → ℂ}

lemma distance_mono (o : ℕ+) (a : r ≤ R) : distanceIn o r ≤ distanceIn o R :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ a) _

lemma pull_mono (o : ℕ+) (d : ℕ) : Monotone (pulledRadius o d) := by
  induction d with
  | zero => exact monotone_id
  | succ d ih => exact fun _ _ v => ih (distance_mono o v)

lemma pull_depth (o : ℕ+) (r : ℕ) : Monotone (fun d => pulledRadius o d r) :=
  monotone_nat_of_le_succ fun d => pull_mono o d (distance_more _ _)

def spanBound (o : ℕ+) (d : ℕ) := 2*pulledRadius o d d + 1

lemma span_bound (o : ℕ+) (a : d ≤ n) (b : r ≤ n) :
    2*pulledRadius o d r + 1 ≤ spanBound o n :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _
    ((pull_depth o r a).trans (pull_mono o n b))) _

def FitsVolume (o : ℕ+) (q : Mesh 1) (d : ℕ) :=
  q.a * ((spanBound o d:ℝ)+1)^3 ≤ 1

lemma volume_often (o : ℕ+) : Recurring (FitsVolume o) := by
  intro L _ d
  have z := (spacing L).mul_const (((spanBound o d:ℝ)+1)^3)
  rw [zero_mul] at z
  filter_upwards [z.eventually (gt_mem_nhds zero_lt_one)] with q h
  exact h.le

def spatialCap (o : ℕ+) (cap : Mesh 1 → ℕ) := reserve (FitsVolume o) cap

lemma spatial_limit (o : ℕ+) (cap : Mesh 1 → ℕ) (h : L ∈ sizes) :
    narrow L (fun q => spanBound o (spatialCap o cap q)) := by
  refine squeeze_zero' ?_ ?_ (spacing L)
  · exact .of_forall fun q => by positivity
  filter_upwards [(volume_often o).ready h cap] with q a
  rw [sq,mul_assoc]
  exact mul_le_of_le_one_right q.pos.le a

end YMCS.Marked.Shell.LocalPhase
end
