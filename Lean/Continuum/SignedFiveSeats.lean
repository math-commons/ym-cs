import SignedFivePatchEnergy
import SignedFivePlaceProbes
/-! Sampling the actual frozen test at the fine site corresponding to a coarse base point. -/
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

def seat (o : ℕ+) (x : Site M) := -(root o x)

lemma seat_inj (o : ℕ+) (M : Shape) : Function.Injective (seat (M:=M) o) := by
  intro x y e
  have v : Cells.start o x = Cells.start o y := by
    simpa only [seat,root,anchor,neg_inj,sub_right_inj] using e
  exact Function.LeftInverse.injective (Cells.parent_start (M:=M) (l:=o)) v

def observed (o : ℕ+) (W : Field M) (h : ∀ x, Facial x (Y x)) (x : Site M) :=
  mask ((h x).frozen_box o W) 0

lemma observed_local (o : ℕ+) (W : Field M) (h : ∀ x, Facial x (Y x)) (x : Site M) :
    block (spanFine o) 2 (observed o W h x) := mask_local _ _ _

lemma observed_exact (o : ℕ+) (W : Field M) (h : ∀ x, Facial x (Y x))
    (x : Site M) (U : Field (Cells.fine o M)) :
    (observed o W h x).f (input (slide (seat o x) U)) = (Y x).w (W * Vacuum.predict o M U) := by
  have z : slide (0:Site (Cells.fine o M)) U = U := by
    funext e
    change U (e.1+0,e.2) = U e
    rw [add_zero]
  simp only [observed,mask,unpack_input,shiftedTo,seat,slide_twice,add_neg_cancel,z]
  simpa [coord,frozen] using (max_eq_left ((Y x).lo (W * Vacuum.predict o M U)))

end YMCS.Marked.Shell.LocalPhase
end
