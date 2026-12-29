import TwinPolar
/-!
# Spread a twist only over the links on the selected straight paths
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step

variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Marked.FiniteLevel.Depth
variable {j m : ℕ} {S : ℝ}

open Prediction
abbrev SlotE (M : Shape) := Site M × Axis

def tax (V : Field M) := ∑ e, defect (V e)

def insertAt (l : ℕ+) (M : Shape) (e : SlotE M × Fin l.val) : SlotE (Cells.fine l M) :=
  (alongAt l e.1.1 e.1.2 e.2.val,e.1.2)

lemma inj (l : ℕ+) (M : Shape) : Function.Injective (insertAt l M) := by
  rintro ⟨⟨x,i⟩,m⟩ ⟨⟨y,j⟩,n⟩ e
  have r : i = j := congrArg Prod.snd e
  subst j
  have a : alongAt l x i m.val = alongAt l y i n.val := congrArg Prod.fst e
  have t := congrArg (Cells.parent l M) a
  rw [Axes.root x i m.isLt,Axes.root y i n.isLt] at t
  subst y
  have v : m = n := Fin.ext (by rw [← Axes.index x i m.isLt,a,Axes.index x i n.isLt])
  rw [v]

def spread (l : ℕ+) (V : Field M) : Field (Cells.fine l M) :=
  Function.extend (insertAt l M) (fun e => V e.1) (fun _ => 1)

lemma on_path (l : ℕ+) (V : Field M) (e : SlotE M × Fin l.val) :
    spread l V (insertAt l M e) = V e.1 :=
  (inj l M).extend_apply _ _ _

lemma spread_tax (l : ℕ+) (V : Field M) :
    tax (spread l V) = l.val * tax V := by
  have eo : defect 1 = 0 := by have a := q_one; unfold soft at a; linarith
  unfold tax
  rw [← sum_subset (subset_univ (univ.image (insertAt l M))) ?_,
    sum_image (inj l M).injOn,Fintype.sum_prod_type]
  · simp only [on_path,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.mul_sum]
  intro e _ he
  have h : ¬∃ x, insertAt l M x = e := by simpa using he
  simp only [spread,Function.extend,dif_neg h,eo]

#print axioms spread_tax

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
