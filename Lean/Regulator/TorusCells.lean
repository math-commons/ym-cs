import LinkVariation
import DigitSymbol
open Finset
namespace YMCS.Torus.Cells
open YMCS.TreeQuotient
open YMCS.TreeQuotient.Wave
noncomputable section
variable {l : ℕ+} {M : Shape}

/-! Explicit periodic cells for a length-l step, without a minimum
count assumption. Both kinds of paths use the starting-site convention. -/

def fine (l : ℕ+) (M : Shape) : Shape := fun i => l * M i

def start (l : ℕ+) (y : Site M) : Site (fine l M) :=
  fun i => ↑(l.val * (y i).val)

def parent (l : ℕ+) (M : Shape) (x : Site (fine l M)) : Site M :=
  fun i => ↑((x i).val / l.val)

lemma start_val (y : Site M) (i : Axis) :
    (start l y i).val = l.val * (y i).val :=
  ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) l.property)

lemma parent_start (y : Site M) : parent l M (start l y) = y := by
  funext i
  rw [parent,start_val]
  have c : (l.val * (y i).val) / l.val = (y i).val := Nat.mul_div_cancel_left _ l.property
  exact (congrArg (fun k : ℕ => (k : ZMod (M i).val)) c).trans (ZMod.natCast_zmod_val _)

lemma scale (b a : ℕ) (n : ℕ) :
    (↑(b * (a % n)) : ZMod (b*n)) = ↑(b*a) := by
  have p : b * (a % n) + (b*n) * (a/n) = b*a := by rw [mul_assoc,← mul_add,Nat.mod_add_div]
  conv_rhs => rw [← p]
  rw [Nat.cast_add,Nat.cast_mul (b*n),ZMod.natCast_self,zero_mul,add_zero]

lemma aligned (y : Site M) (i : Axis) :
    start l (y + Prediction.d M i) = start l y + l.val • Prediction.d (fine l M) i := by
  funext k
  by_cases e : i=k
  · subst k
    simp only [start,Pi.add_apply,Prediction.d,Pi.single_eq_same,Pi.smul_apply]
    rw [nsmul_eq_mul]
    rw [show y i + 1 = (↑((y i).val+1) : ZMod (M i).val) by
      rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val],ZMod.val_natCast]
    change (↑(l.val * (((y i).val+1) % (M i).val)) : ZMod (l.val * (M i).val)) = _
    rw [scale,mul_add,mul_one,Nat.cast_add,mul_one]
    rfl
  simp [start,Prediction.d,Pi.single_eq_of_ne (Ne.symm e)]

def axisWord (a : Axis) (m n : ℕ) : Word Axis :=
  List.replicate (m-n) (a,false) ++ List.replicate (n-m) (a,true)

lemma signed_offset (d : Axis → Site M) (a : Axis) (m n : ℕ) :
    offset d (axisWord a m n) = m • d a - n • d a := by
  simp only [axisWord,offset,List.map_append,List.map_replicate,List.sum_append,
    List.sum_replicate,signed,Bool.false_eq_true,if_false,if_true,smul_neg]
  have e : (m-n) + n = (n-m) + m := by omega
  rw [← sub_eq_add_neg]
  apply sub_eq_sub_iff_add_eq_add.mpr
  rw [← add_smul,e,add_smul,add_comm]

def ordered (m n : Axis → ℕ) : Word Axis :=
  axisWord 0 (m 0) (n 0) ++ axisWord 1 (m 1) (n 1) ++ axisWord 2 (m 2) (n 2)

lemma ordered_offset (d : Axis → Site M) (m n : Axis → ℕ) :
    offset d (ordered m n) = ∑ a, (m a • d a - n a • d a) := by
  have app (u v : Word Axis) :
      offset d (u ++ v) = offset d u + offset d v := by simp [offset]
  rw [ordered,app,app,signed_offset,signed_offset,signed_offset,Fin.sum_univ_three]

def tree (l : ℕ+) (M : Shape) (x : Site (fine l M)) :=
  ordered (fun i => (x i).val % l.val) 0

lemma root (y : Site M) : tree l M (start l y) = [] := by
  simp [tree,ordered,axisWord,start_val]

lemma endpoint (x : Site (fine l M)) :
    start l (parent l M x) + offset (Prediction.d (fine l M)) (tree l M x) = x := by
  rw [tree,ordered_offset]
  funext i
  have low : (x i).val / l.val < (M i).val := (Nat.div_lt_iff_lt_mul l.property).mpr
    ((Nat.mul_comm l.val (M i).val) ▸ (ZMod.val_lt (x i)))
  simp only [Pi.add_apply,start,parent,ZMod.val_natCast_of_lt low,Finset.sum_apply,Pi.zero_apply,
    zero_smul,sub_zero,Pi.smul_apply,Prediction.d]
  rw [sum_eq_single i]
  · rw [Pi.single_eq_same,nsmul_eq_mul,mul_one,add_comm,← Nat.cast_add,Nat.mod_add_div,
      ZMod.natCast_zmod_val]
  · intro j _ ne
    rw [Pi.single_eq_of_ne (Ne.symm ne),smul_zero]
  · simp

abbrev Seeds (l : ℕ+) := Wave.Four Axis l.val

def walks (l : ℕ+) (r : Seeds l) : Word Axis :=
  ordered (fun i => (r.1 i).val + (r.2.1 i).val)
    (fun i => (r.2.2.1 i).val + (r.2.2.2 i).val)

lemma positions (d : Axis → Site M) (r : Seeds l) :
    offset d (walks l r) = four d r := by
  simp only [walks,ordered_offset,add_smul,sum_sub_distrib,sum_add_distrib,four,vec,
    Pi.neg_apply,smul_neg,sum_neg_distrib]
  abel

def grid (l : ℕ+) (M : Shape) : Grid (Site (fine l M)) (Site M) Axis (Seeds l) where
  d := Prediction.d (fine l M)
  D := Prediction.d M
  l := l.val
  corner := start l
  cell := parent l M
  anchor := parent_start
  aligned := aligned
  tree := tree l M
  root := root
  reach := endpoint
  walks := walks l
  w _ := (Fintype.card (Seeds l) : ℂ)⁻¹
  sum := by
    have h : (Fintype.card (Seeds l) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ h]

theorem formula (P : Wave (Site (fine l M))) (a : Axis → ℂ) :
    (grid l M).full (P.field a) =
      (fun y i => P.χ (start l y) * a i * (l.val * P.R l.val (Prediction.d (fine l M) i))
        * P.A l.val (Prediction.d (fine l M)))
        - grad (Prediction.d M) ((grid l M).leg (P.field a)) :=
  P.full_symbol (grid l M) rfl l.property (positions _) (fun _ => rfl) a

def predict (l : ℕ+) (M : Shape) (U : YMCS.Torus.Field (fine l M)) (y : Site M) (a : Axis) :=
  Prediction.prediction U (start l y) (grid l M).w
    (fun r => walks l r ++ (segment a l.val ++ rev (walks l r))) (segment a l.val)

/-- The actual normalized compact prediction on a varying fine lattice
field has the derivative used by the quotient minimum, componentwise. -/
theorem derivative {U : ℝ → YMCS.Torus.Field (fine l M)} {v : Site (fine l M) × Axis → Block}
    (h : ∀ x, Prediction.Jet (fun t => (U t x).val) (v x))
    (y : Site M) (a : Axis) (i j : Color) :
    HasDerivAt (fun t => predict l M (U t) y a i j)
      ((grid l M).full (Prediction.component v i j) y a) 0 :=
  Prediction.tree_derivative h (grid l M) rfl y a i j

end
end YMCS.Torus.Cells
