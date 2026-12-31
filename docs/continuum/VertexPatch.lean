import WilsonColumns
import ParityDiracVertex
/-!
# Uniform bound and endpoint support of a differentiated link
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Grid.Cube
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
variable {m : ℕ+}
open YMCS.Curvature.Block.Wilson
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep
open YMCS.CloverTail

def patch (x : Point m) (i : Axis) : Finset (Torus.State (cube m)) := (insert x {Torus.step x i} : Finset (Point m)) ×ˢ (univ : Finset (Torus.Color × Torus.Spin))

theorem patch_size (x : Point m) (i : Axis) : #(patch x i) ≤ 8 := by
  have h : #({x,Torus.step x i} : Finset (Point m)) ≤ 2 := by
    simpa only [card_singleton] using card_insert_le x ({Torus.step x i} : Finset (Point m))
  rw [patch,card_product,card_univ]
  have a : Fintype.card (Torus.Color × Spin) = 4 := by simp [Torus.Color,Spin]
  rw [a]
  exact Nat.mul_le_mul_right _ h

theorem patch_near (x : Point m) (i : Axis) (a : Torus.State (cube m)) (h : a ∈ patch x i) :
    sep x a.1 ≤ 1 := by
  simp only [patch,mem_product,mem_insert,mem_singleton] at h
  rcases h.1 with e|e
  · rw [e,WilsonLoop.Marked.Ball.Slot.PairSum.gap,dist_self]; norm_num
  · rw [e]; exact WilsonFree.step_len x i

def kit {ι : Type} [Fintype ι] (f : ι → ℂ) := 1 + ∑ i, ‖f i‖
lemma kit_pos {ι : Type} [Fintype ι] (f : ι → ℂ) : 0 < kit f := by
  unfold kit
  positivity
lemma kit_le {ι : Type} [Fintype ι] (f : ι → ℂ) (i : ι) : ‖f i‖ ≤ kit f :=
  (single_le_sum (f:=fun j => ‖f j‖) (fun _ _ => norm_nonneg _) (mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

def colorPart (p : Axis × Torus.Color × Torus.Color) : ℂ :=
  Vacuum.algebra (Pi.single p.1 1) p.2.1 p.2.2
def spinPart (p : Bool × Axis × Spin × Spin) : ℂ :=
  (if p.1 then (1 + gamma p.2.1) else (1 - gamma p.2.1)) p.2.2.1 p.2.2.2 / 2


#print axioms patch_size
#print axioms patch_near

end YMCS.Torus.ParityClover.Grid.Cube
end
