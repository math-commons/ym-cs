import CellEnvelope
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

variable {m : ℕ}


lemma face_mono (e : Site M × Axis) (q : r ≤ s) (V : Field M) :
    (badFace s e).w V ≤ (badFace r e).w V := by
  simp only [badFace,Test.restrict,Set.indicator,Set.mem_setOf_eq,Test.sure]
  split_ifs <;> linarith

lemma faces_mono (p : X.good) (a : W.positive) (h : Faces W X r A) (q : r ≤ s) (t : D ≤ A) :
    Faces W X s D := by
  intro e
  have k : exp (-A) ≤ exp (-D) := exp_le_exp.mpr (neg_le_neg t)
  have b := face_mono e q
  exact ⟨(div_le_div_of_nonneg_right
    (integral_mono ((badFace s e).weight X.ie) ((badFace r e).weight X.ie)
      (fun V => mul_le_mul_of_nonneg_left (b V) (p V).left)) a.1.le).trans ((h e).1.trans k),
    (div_le_div_of_nonneg_right
    (integral_mono ((badFace s e).weight X.ip) ((badFace r e).weight X.ip)
      (fun V => mul_le_mul_of_nonneg_left (b V) (p V).right)) a.2.le).trans ((h e).2.trans k)⟩

lemma trivial_faces (h : ForwardHistory l τ R R k n B W X X) (q : A ≤ 0) :
    Faces W X r A := by
  obtain ⟨c,a,_⟩ := h.original
  have g := (h.process.pairs c).1
  have b : 1 ≤ exp (-A) := one_le_exp_iff.mpr (neg_nonneg.mpr q)
  intro e
  let f := badFace r e
  obtain ⟨_,x,y⟩ := h.process.totals
  have i : f.pure X ≤ W.zE :=
    (integral_mono (f.weight X.ie) X.ie
      (fun V => mul_le_of_le_one_right (g V).left (f.hi V))).trans_eq x
  have j : f.doubled X ≤ W.zP :=
    (integral_mono (f.weight X.ip) X.ip
      (fun V => mul_le_of_le_one_right (g V).right (f.hi V))).trans_eq y
  exact ⟨((div_le_one a.1).mpr i).trans b,((div_le_one a.2).mpr j).trans b⟩

end
end YMCS.Torus.Vacuum.Forest
