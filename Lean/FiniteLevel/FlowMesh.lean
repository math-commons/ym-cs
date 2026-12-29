import FlowWindow
/-!
# Real inverse couplings throughout a dyadic interval with a legal reference cube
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

def PeriodBand (j : ℕ) (β : ℝ) := β ∈ Set.Icc (base j) (2*base j)

lemma PeriodBand.pos (h : PeriodBand j β) : 0 < β := (base_pos _).trans_le h.1

lemma PeriodBand.cut (h : PeriodBand j β) : 4/β ≤ 1/4 := by
  have a : 16 ≤ β := le_trans (le_mul_of_one_le_right (by norm_num)
    (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n:=j))) h.1
  rw [div_le_div_iff₀ h.pos (by norm_num)]
  linarith

lemma reference (h : PeriodBand j β) :
    ∃ d : ℕ+, 2 ≤ d.val ∧ |4/β*d.val - 1| ≤ 4/β/2 := by
  let B : FiveBox.Schedule := ⟨1,4,2,one_pos,by decide,by decide⟩
  let q : Mesh 1 := B.mesh 0 (panel 0 1)
  refine Shell.MarkFlow.nearest_ref q (div_pos (by norm_num) h.pos) ?_
  change _ ≤ B.spacing 0
  simpa [B,FiveBox.Schedule.spacing,FiveBox.Schedule.count] using h.cut

def meshAt (n m : ℕ) (h : PeriodBand j β) : Mesh 1 where
  a := 4/β
  pos := div_pos (by norm_num) h.pos
  sides := (regularGrid m).lattice (panel n 1) (j+1)
  counts := ((regularGrid m).mesh (j+1) (panel n 1)).counts
  ref := (reference h).choose
  ref_count := (reference h).choose_spec.1
  nearest := (reference h).choose_spec.2

theorem exact_value (n m l : ℕ) (h : PeriodBand j β) :
    Thin.raw 1 l (meshAt n m h) = exp (board l n m j β) := by
  have t : (replicateSides (timeCopies ⟨2,by decide⟩) (meshAt n m h)).sides =
      (regularGrid m).lattice (panel n 2) (j+1) :=
    congrArg Torus.Mesh.sides (panel_copy (regularGrid m) n (j+1))
  have b : beta 1 (4/β) = β := by unfold beta; have := h.pos; field_simp
  rw [Thin.raw,Slab.rawMoment,dif_pos (by decide : 0 < 2),
    Nat.cast_ofNat,← Real.exp_neg,neg_sub,physicalLog,physicalLog,t]
  change exp (2 * log (Torus.Z _ (beta 1 (4/β)) _).re - log (Torus.Z _ (beta 1 (4/β)) _).re) = _
  rw [b]
  rfl

#print axioms reference
#print axioms exact_value

end YMCS.Marked.FiniteLevel.Flow
