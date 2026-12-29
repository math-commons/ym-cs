import MicroLimit
/-!
# Legal reference counts for coupling bands beyond one doubling
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb
namespace Halving
variable {B t : ℝ} {z : ℂ} {d : ℕ}
 
structure Above (j : ℕ) (β : ℝ) : Prop where
  lower : base j ≤ β

lemma Above.pos (h : Above j β) : 0 < β := (base_pos _).trans_le h.lower

lemma Above.cut (h : Above j β) : 4/β ≤ 1/4 := by
  have a : 16 ≤ β := le_trans (le_mul_of_one_le_right (by norm_num)
    (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=j))) h.lower
  rw [div_le_div_iff₀ h.pos (by norm_num)]
  linarith

lemma anchor (h : Above j β) :
    ∃ d : ℕ+, 2 ≤ d.val ∧ |4/β*d.val - 1| ≤ 4/β/2 := by
  let B : FiveBox.Schedule := ⟨1,4,2,one_pos,by decide,by decide⟩
  let q : Mesh 1 := B.mesh 0 (panel 0 1)
  refine Shell.MarkFlow.nearest_ref q (div_pos (by norm_num) h.pos) ?_
  change _ ≤ B.spacing 0
  simpa [B,FiveBox.Schedule.spacing,FiveBox.Schedule.count] using h.cut

def finer (n m : ℕ) (h : Above j β) : Mesh 1 where
  a := 4/β
  pos := div_pos (by norm_num) h.pos
  sides := (regularGrid m).lattice (panel n 1) (j+1)
  counts := ((regularGrid m).mesh (j+1) (panel n 1)).counts
  ref := (anchor h).choose
  ref_count := (anchor h).choose_spec.1
  nearest := (anchor h).choose_spec.2

theorem reading (n m l : ℕ) (h : Above j β) :
    Thin.raw 1 l (finer n m h) = exp (board l n m j β) := by
  have t : (replicateSides (timeCopies ⟨2,by decide⟩) (finer n m h)).sides =
      (regularGrid m).lattice (panel n 2) (j+1) :=
    congrArg Torus.Mesh.sides (panel_copy (regularGrid m) n (j+1))
  have b : beta 1 (4/β) = β := by unfold beta; have := h.pos; field_simp
  rw [Thin.raw,Slab.rawMoment,dif_pos (by decide : 0 < 2),
    Nat.cast_ofNat,← Real.exp_neg,neg_sub,physicalLog,physicalLog,t]
  change exp (2 * log (Torus.Z _ (beta 1 (4/β)) _).re - log (Torus.Z _ (beta 1 (4/β)) _).re) = _
  rw [b]
  rfl


#print axioms Above.pos
#print axioms Above.cut
#print axioms anchor
#print axioms reading

end Halving

end YMCS.Marked.FiniteLevel.Flow
