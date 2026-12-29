import RegularBlock
import DisplacedCharge
import VerticalScore

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

def fill (x : Space2 l M) : Space (fine l M) := fun e =>
  if h : marked l M e then 0 else (x ⟨e,h⟩).ofLp

def restrictFree (l : ℕ+) (M : Shape) (x : Space (fine l M)) : Space2 l M :=
  WithLp.toLp 2 fun e : Free l M => WithLp.toLp 2 (x e.val)

lemma retract (x : Space2 l M) : restrictFree l M (fill x) = x := by
  ext e i
  change fill x e.val i = _
  rw [fill,dif_neg e.property]

lemma fill_zero : fill (0:Space2 l M) = 0 := by
  funext e
  rw [fill]
  split <;> rfl

lemma fill_scale (t : ℝ) (x : Space2 l M) : fill (t • x) = t • fill x := by
  funext e
  rw [Pi.smul_apply,fill,fill]
  split
  · exact (smul_zero _).symm
  · rfl

lemma regular_fill (x : Space2 l M) : ContDiffAt ℝ ω fill x := by
  rw [contDiffAt_pi]
  intro e
  simp only [fill]
  split
  · exact contDiffAt_const
  · rw [contDiffAt_pi]
    intro j
    exact (contDiffAt_piLp 2).mp ((contDiffAt_piLp 2).mp
      (contDiffAt_id (𝕜 := ℝ) (n := ω) (x := x)) _) j

lemma regular_restrict (x : Space (fine l M)) : ContDiffAt ℝ ω (restrictFree l M) x := by
  rw [contDiffAt_piLp]
  intro e
  rw [contDiffAt_piLp]
  intro j
  exact contDiffAt_pi.mp (contDiffAt_pi.mp
    (contDiffAt_id (𝕜 := ℝ) (n := ω) (x := x)) e.val) j

def rawPoint (x : Space2 l M) := lift (fill x)
def rawCoord (l : ℕ+) (M : Shape) (U : Field (fine l M)) := restrictFree l M (coord U)

lemma raw_zero : rawPoint (0:Space2 l M) = 1 := by rw [rawPoint,fill_zero,lift_zero]

lemma raw_tree_point (x : Space2 l M) : OnTree l M (rawPoint x) := by
  refine tree_iff.mpr fun e => ?_
  change curve (fill x e.val) 1 = _
  rw [fill,dif_pos e.property]
  exact congrFun (lift_zero (M := fine l M)) e.val

lemma return_tree {U : Field (fine l M)} (h : OnTree l M U) :
    fill (rawCoord l M U) = coord U := by
  funext e
  rw [fill]
  split
  next he =>
    have q := tree_iff.mp h ⟨e,he⟩
    change U e = 1 at q
    funext i
    simp [coord,q,color,one_apply]
  · rfl

theorem raw_recover : ∀ᶠ U in 𝓝 (1:Field (fine l M)), OnTree l M U →
    rawPoint (rawCoord l M U) = U := by
  filter_upwards [recover_near] with U hu ht
  rw [rawPoint,return_tree ht,hu]

lemma raw_coord_one : rawCoord l M 1 = 0 := by
  rw [rawCoord,coord_one,← fill_zero (l := l) (M := M),retract]

lemma rawCoord_tends : Tendsto (rawCoord l M) (𝓝 1) (𝓝 0) :=
  ((regular_restrict (l := l) (M := M) 0).continuousAt.tendsto.comp cont_coord)

lemma raw_tends : Tendsto (rawPoint (l := l) (M := M)) (𝓝 0) (𝓝 1) := by
  have h := (cont_lift (M := fine l M)).continuousAt.comp (regular_fill (0:Space2 l M)).continuousAt
  simpa only [ContinuousAt,Function.comp_apply,fill_zero,lift_zero] using! h

end
end YMCS.Torus.Vacuum.Slice
