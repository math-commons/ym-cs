import TaylorMean
import AttachSeries
import AttachMean

/-!
# One auxiliary label in the presence of a distributed marked background

An arbitrary second alphabet is priced by its real-site rows. Only the
distinguished class of terms needs a finite total charge.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

variable {ι α β γ : Type} [LinearOrder ι]
    (V : Input ι α Colour.Triple ℂ) (W : Input ι β Colour.Triple ℂ)
    (U : Input ι γ Colour.Triple ℂ) (P : Parameters)

def join : Input ι (α ⊕ β) Colour.Triple ℂ where
  S := Sum.elim V.S W.S
  p := Sum.elim V.p W.p
  pos := by rintro (a|a); exact V.pos a; exact W.pos a
  d := Sum.elim V.d W.d
  extra := by rintro (a|a); exact V.extra a; exact W.extra a
  loc := fun | .inl a => V.loc a | .inr a => W.loc a
  incl := by rintro (a|a); exact V.incl a; exact W.incl a
  coord := fun | .inl a => V.coord a | .inr a => W.coord a
  meas := by rintro (a|a); exact V.meas a; exact W.meas a
  odd := by rintro (a|a); exact V.odd a; exact W.odd a
  unit := by rintro (a|a); exact V.unit a; exact W.unit a
  coeff := Sum.elim V.coeff W.coeff

def Distributed : Prop :=
  ∀ (F : Finset β) i, (∑ a ∈ F with i ∈ W.S a,
    Real.exp (8*(W.S a).card)*W.charge P a) ≤ 1/2

def Target : Prop :=
  ∀ F : Finset γ, (∑ a ∈ F,
    Real.exp (8*((U.S a).card+1:ℝ))*U.charge P a) ≤ 1/2

def augmented := YMCS.Marked.Rows.attach (join V W) U (fun _ => (0 : Fin 1))

theorem join_price (v : Row V P) (w : Distributed W P) (F : Finset (α ⊕ β)) (i : ι) :
    (∑ a ∈ F with i ∈ (join V W).S a,
      Real.exp (8*((join V W).S a).card)*(join V W).charge P a) ≤ P.C + 1/2 := by
  rw [sum_filter,← toLeft_disjSum_toRight (u := F),sum_disjSum]
  have h := v F.toLeft i
  have k := w F.toRight i
  rw [sum_filter] at h k
  exact add_le_add h k

theorem augmented_row [LinearOrder (ι ⊕ Fin 1)] (s : Spare P)
    (v : Row V P) (w : Distributed W P) (u : Target U P) :
    Row (augmented V W U) (twice P s) := by
  intro F x
  rw [sum_filter,← toLeft_disjSum_toRight (u := F),sum_disjSum]
  refine le_trans ?_ (show P.C + 1/2 + 1/2 ≤ (twice P s).C from ?_)
  · apply add_le_add
    · rcases x with i | i
      · have a := join_price V W P v w F.toLeft i
        rw [sum_filter] at a
        simpa [augmented,YMCS.Marked.Rows.attach,Input.charge,twice,left] using a
      · have := P.hc
        simpa [augmented,YMCS.Marked.Rows.attach,twice,left] using (show 0 ≤ P.C + 1/2 by linarith)
    · refine le_trans (sum_le_sum fun a _ => ?_) (u F.toRight)
      simp only [augmented,YMCS.Marked.Rows.attach,Input.charge,twice,Sum.elim_inr,
        card_insert_of_notMem (skip _ _),card_map,Nat.cast_add,Nat.cast_one]
      split
      · exact le_rfl
      · have := P.rp
        positivity
  · change _ ≤ 2*P.C
    linarith [P.hc]

theorem Distributed.row (w : Distributed W P) : Row W P :=
  fun F i => (w F i).trans (by linarith [P.hc])

#print axioms join_price
#print axioms augmented_row
#print axioms Distributed.row
end YMCS.Torus.WilsonLoop.Marked
