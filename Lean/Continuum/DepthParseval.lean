import SchurPosition
import Mathlib.Tactic.FieldSimp

/-! Orthogonality of the digit representatives on a single alias fiber.
All shapes are allowed, including those with a side of length one. -/
set_option autoImplicit false
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Schur.Depth
open YMCS.TreeQuotient YMCS.Torus.Cells
noncomputable section

variable {M : Shape} {l : ℕ+}

abbrev Digits (l : ℕ+) := Wave.Digit Axis l.val

def pos (M : Shape) (r : Digits l) := Wave.vec (Prediction.d (fine l M)) r

lemma digit_coord (M : Shape) (r : Digits l) (i : Axis) :
    pos M r i = ↑(r i).val := by
  simp only [pos,Wave.vec,Finset.sum_apply,Pi.smul_apply,Prediction.d]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [Pi.single_eq_same,nsmul_eq_mul,mul_one]
  intro j _ h
  rw [Pi.single_eq_of_ne (Ne.symm h),smul_zero]

lemma digit_unique (r s : Digits l) (x : Site M) :
    cornerHom l M x + (pos M r - pos M s) = 0 ↔ x = 0 ∧ r = s := by
  constructor
  · intro h
    rw [← add_sub_assoc,sub_eq_zero] at h
    have c (i : Axis) : l.val*(x i).val + (r i).val = (s i).val := by
      have bound : l.val*(x i).val + (r i).val < l.val*(M i).val := by
        calc
          _ < l.val*(x i).val + l.val := Nat.add_lt_add_left (r i).isLt _
          _ = l.val*((x i).val+1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (ZMod.val_lt _)
      have e := congrFun h i
      change start l x i + pos M r i = pos M s i at e
      rw [start,digit_coord,digit_coord,← Nat.cast_add] at e
      have q := congrArg ZMod.val e
      erw [ZMod.val_natCast_of_lt bound,ZMod.val_natCast_of_lt
        ((s i).isLt.trans_le (Nat.le_mul_of_pos_right l.val (M i).pos))] at q
      exact q
    have z (i : Axis) : (x i).val = 0 := by
      by_contra! v
      have j := Nat.le_mul_of_pos_right l.val (Nat.pos_of_ne_zero v)
      have w := (s i).isLt
      have a := c i
      omega
    refine ⟨funext fun i => ZMod.val_injective _ (by simpa using z i),?_⟩
    funext i
    exact Fin.ext (by simpa [z] using c i)
  rintro ⟨rfl,rfl⟩
  simp

lemma orthogonal (q : Mode M) (r s : Digits l) :
    (∑ p ∈ fiber l q, p (pos M r - pos M s)) =
      if r = s then (l.val:ℂ)^3 else 0 := by
  by_cases e : r = s
  · subst s
    simp [fiber_card]
  let z := pos M r - pos M s
  have vanished (x : Site M) : cornerHom l M x + z ≠ 0 :=
    fun a => e ((digit_unique r s x).mp a).2
  have f (p : Mode (fine l M)) (x : Site M) :
      (foldMode l M p - q) x * p z = p (cornerHom l M x + z) * q (-x) := by
    rw [AddChar.sub_apply,p.map_add_eq_mul]
    change p (cornerHom l M x) * q (-x) * p z = _
    ring
  have g : (∑ p : Mode (fine l M), (∑ x, (foldMode l M p - q) x) * p z) = 0 := by
    simp only [sum_mul,f]
    rw [sum_comm]
    simp only [← sum_mul,AddChar.sum_apply_eq_ite,if_neg (vanished _),zero_mul,sum_const_zero]
  simp only [AddChar.sum_eq_ite,sub_eq_zero,ite_mul,zero_mul,← sum_filter,← mul_sum] at g
  rw [if_neg e]
  exact (mul_eq_zero.mp g).resolve_left (nzVolume M)

def digitWeight (l : ℕ+) (M : Shape) (p : Mode (fine l M)) (i : Axis) : ℝ :=
  Complex.normSq ((wave p).R l.val (Prediction.d (fine l M) i))

def boxWeight (l : ℕ+) (M : Shape) (p : Mode (fine l M)) :=
  ∏ i, digitWeight l M p i

lemma digit_card (l : ℕ+) : Fintype.card (Digits l) = l.val^3 := by
  simp [Digits,Wave.Digit,Axis]

lemma box_formula (l : ℕ+) (M : Shape) (p : Mode (fine l M)) :
    (boxWeight l M p : ℂ) =
      (∑ r : Digits l, ∑ s : Digits l, p (pos M r - pos M s)) / ((l.val:ℂ)^3)^2 := by
  let d := Prediction.d (fine l M)
  have u : (∏ i, (wave p).R l.val (d i)) =
      (∑ r : Digits l, p (pos M r)) / (l.val:ℂ)^3 := by
    rw [← (wave p).digit_mean d l.val,← show (Fintype.card (Digits l):ℂ) = (l.val:ℂ)^3 by
      rw [digit_card,Nat.cast_pow]]
    rfl
  have e : boxWeight l M p = Complex.normSq (∏ i, (wave p).R l.val (d i)) := by
    rw [map_prod]; rfl
  rw [e,u,Complex.normSq_eq_conj_mul_self,map_div₀,map_sum,map_pow, map_natCast]
  simp only [inv_char,sub_eq_add_neg,p.map_add_eq_mul,← mul_sum,← sum_mul]
  ring

theorem sum_box (l : ℕ+) (q : Mode M) : ∑ p ∈ fiber l q, boxWeight l M p = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  simp only [box_formula,← sum_div]
  rw [sum_comm]
  simp_rw [sum_comm (s := fiber l q),orthogonal]
  simp only [Fintype.sum_ite_eq,sum_const,card_univ,digit_card,
    nsmul_eq_mul,Nat.cast_pow]
  have e : (l.val : ℂ) ≠ 0 := by exact_mod_cast l.pos.ne'
  field_simp

end
end YMCS.Torus.Schur.Depth
