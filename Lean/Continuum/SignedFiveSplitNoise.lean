import SignedFiveNoiseSites
import SignedFiveResponses
/-! Conditional on the common noise, split the pass weight into affected and unaffected sites. -/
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

variable {M : Shape} {o : ℕ+} {τ ρ : ℝ}
variable {X : Site M → Site N} {D H : Finset (Site M)} {B₀ : Site M → Probe}

variable {Y : Site M → Comparison.Test M} {W : Field M} {z : Site M}
open Torus.Vacuum.Colour

def clearSet (S : Finset (Site M)) (W : Field M) (ρ : ℝ) := S \ affected W ρ
def dirtySet (S : Finset (Site M)) (W : Field M) (ρ : ℝ) := S ∩ affected W ρ

def skipProbe (f : Probe) : Probe where
  f U := 1-f.f U
  meas := measurable_const.sub f.meas
  pos U := sub_nonneg.mpr (f.hi U)
  hi U := sub_le_self _ (f.pos U)

lemma skip_local (b : block r 2 f) : block r 2 (skipProbe f) := by
  intro U V e
  simp only [skipProbe,b U V e]

lemma split_noise (o : ℕ+) (W : Field M) (ρ : ℝ) (h : ∀ x, Facial x (Y x))
    (S : Finset (Site M)) (U : Field (Cells.fine o M)) :
    (pass Y S).w (W * Vacuum.predict o M U) =
      gathered (seat o) (dirtySet S W ρ) (fun x => skipProbe (observed o W h x)) U *
      bypass (seat o) (clearSet S W ρ) (observed o (clipField W ρ) h) U := by
  let F := fun x => 1 - (Y x).w (W * Vacuum.predict o M U)
  change ∏ x ∈ S, F x = _
  have e : S = dirtySet S W ρ ∪ clearSet S W ρ := by
    ext x
    rw [dirtySet,clearSet,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have d : Disjoint (dirtySet S W ρ) (clearSet S W ρ) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 (mem_inter.mp a).2
  conv_lhs => rw [e,prod_union d]
  simp only [gathered,bypass,skipProbe,observed_exact,F]
  congr 1
  refine prod_congr rfl fun i b => congrArg (fun a : ℝ => 1-a) ?_
  have g := (mem_sdiff.mp b).2
  exact (h i _ _ (fun j => by simp only [Pi.mul_apply,clip_away g j])
    (fun j l => by simp only [Pi.mul_apply,clip_next g j l])).symm

end YMCS.Marked.Shell.LocalPhase
end
