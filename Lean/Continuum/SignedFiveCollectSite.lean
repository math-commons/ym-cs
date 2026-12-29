import SignedFiveExteriorMoment
import SignedFiveProducts
/-! Regroup all insertions at the same periodic point, including repetitions. -/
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
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

variable {z : Fin n → Site N} {v : Fin n → Probe} {H : Fin n → Field N → ℂ}

def anchors (z : Fin n → Site N) (j : Fin n) := z j - pivot N

def together (z : Fin n → Site N) (v : Fin n → Probe) (x : Site N) : Probe where
  f U := ∏ j with anchors z j = x, (v j).f U
  meas := Finset.measurable_prod _ fun i _ => (v i).meas
  pos U := prod_nonneg fun i _ => (v i).pos U
  hi U := prod_le_one (fun i _ => (v i).pos U) (fun i _ => (v i).hi U)

def anchorSet (z : Fin n → Site N) := univ.image (anchors z)

lemma anchorSet_le (z : Fin n → Site N) : (anchorSet z).card ≤ n := by
  simpa only [anchorSet,card_univ,Fintype.card_fin] using
    (card_image_le (s:=univ) (f:=anchors z))

lemma together_local (h : ∀ j, block r 2 (v j)) (x : Site N) :
    block r 2 (together z v x) := by
  intro U V e
  simp only [together,fun i => h i U V e]

lemma together_value (z : Fin n → Site N) (v : Fin n → Probe) :
    spoke z v = inserted (anchorSet z) (together z v) := by
  funext U
  have a : ∀ j ∈ (univ:Finset (Fin n)), anchors z j ∈ anchorSet z :=
    fun j h => mem_image_of_mem _ h
  let g := fun j => (v j).f (input (slide (anchors z j) U))
  change (∏ j, (g j:ℂ)) = _
  rw [← Complex.ofReal_prod,← prod_fiberwise_of_maps_to a g]
  apply congrArg Complex.ofReal
  refine prod_congr rfl fun x _ => prod_congr rfl fun j b => ?_
  unfold g
  rw [(mem_filter.mp b).2]

end YMCS.Marked.Shell.LocalPhase
end
