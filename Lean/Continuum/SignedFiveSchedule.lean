import SignedFiveRowRest
import SignedFiveMixedBound
/-! An exact row of translated local probes indexed by an arbitrary finite set. -/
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


open Torus.Bridge
variable {ι : Type} {S A B : Finset ι} {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

def line (S : Finset ι) (x : ι → Index) (u : ι → Probe) : Probe where
  f U := ∏ j ∈ S, (carried (x j) (u j)).f U
  meas := Finset.measurable_prod _ fun _ _ => (carried _ _).meas
  pos U := prod_nonneg fun _ _ => (carried _ _).pos U
  hi U := prod_le_one (fun _ _ => (carried _ _).pos U) (fun _ _ => (carried _ _).hi U)

def instant (x : ι → Index) := fun i => x i 2

def rewind (x : ι → Index) (b : ℕ) := fun i (d : Axis) => if d = 2 then x i d-b else x i d

lemma line_zero (x : ι → Index) (u : ι → Probe) : line ∅ x u = .empty := by
  apply equal_mask
  intro U
  simp only [line,prod_empty]
  rfl

lemma rewind_time (x : ι → Index) (b : ℕ) : instant (rewind x b) = fun i => instant x i - b := by
  funext i
  simp only [instant,rewind,if_true]

lemma rewind_travel (x : ι → Index) (U : Input) (b : ℕ) (i : ι) (e : b ≤ instant x i) :
    Unpaired.travel (rewind x b i) (Unpaired.later b U) = Unpaired.travel (x i) U := by
  funext z
  unfold Unpaired.travel Unpaired.later
  have a : Unpaired.advance b (rewind x b i+z.1) = x i + z.1 := by
    funext d
    simp only [Unpaired.advance,Pi.add_apply,rewind]
    unfold instant at e
    split <;> first | rfl | subst d; omega
  rw [a]

lemma concatenate (S : Finset ι) (x : ι → Index) (u : ι → Probe) (p : 0 < b) :
    line S x u = follow (b-1) (line (early S (instant x) b) x u)
      (line (late S (instant x) b) (rewind x b) u) := by
  apply equal_mask
  intro U
  change (line S x u).f U = (line (early S (instant x) b) x u).f U * (line (late S (instant x) b) (rewind x b) u).f (Unpaired.later (b-1+1) U)
  rw [Nat.sub_add_cancel p]
  simp only [line]
  rw [← split_prod S (instant x) b]
  congr 1
  refine prod_congr rfl fun i h => ?_
  exact (congrArg (u i).f (rewind_travel x U b i (mem_filter.mp h).2)).symm

end YMCS.Marked.Shell.LocalPhase
end
