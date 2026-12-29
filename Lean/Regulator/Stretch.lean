import SchurModes

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}

variable {N P : Shape} {a b : ℕ+}

/-! Use the action on coordinate generators to specify the restriction
of characters. This avoids casts between the two associations of a
product of physical counts. -/

structure Stretch (a : ℕ+) (N M : Shape) where
  shape : N = fine a M
  down : Mode N → Mode M
  read (p : Mode N) (i : Axis) :
    down p (Prediction.d M i) = p (Prediction.d N i) ^ a.val

namespace Stretch

def fixed (a : ℕ+) (M : Shape) : Stretch a (fine a M) M :=
  ⟨rfl,foldMode a M,fun p i => folded p i⟩

def id (M : Shape) : Stretch 1 M M where
  shape := by funext i; simp [fine]
  down p := p
  read p i := by simp

def comp (s : Stretch a N M) (t : Stretch b M P) : Stretch (a*b) N P where
  shape := by
    rw [s.shape,t.shape]
    funext i
    exact (mul_assoc a b (P i)).symm
  down p := t.down (s.down p)
  read p i := by rw [t.read,s.read,PNat.mul_coe,pow_mul]

lemma eq_fixed (s : Stretch a (fine a M) M) : s = fixed a M := by
  cases s with
  | mk sh f rd =>
    have e : f = foldMode a M := by
      funext p
      apply mode_ext
      intro i
      rw [freq,freq,rd,folded]
    subst f
    rfl

def digit (a : ℕ+) (z : ℂ) : ℂ := (∑ j ∈ range a.val, z^j) / a.val

lemma multiply (a b : ℕ+) (z : ℂ) :
    digit a z * digit b (z ^ a.val) = digit (a*b) z := by
  by_cases e : z = 1
  · have ha : (a.val:ℂ) ≠ 0 := by exact_mod_cast a.property.ne'
    have hb : (b.val:ℂ) ≠ 0 := by exact_mod_cast b.property.ne'
    simp [digit,e,ha,hb]
  have identity :
      (∑ j ∈ range a.val, z^j) * (∑ j ∈ range b.val, (z ^ a.val)^j) =
        ∑ j ∈ range (a.val*b.val), z^j := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr e)
    rw [mul_right_comm,geom_sum_mul,mul_comm,geom_sum_mul,geom_sum_mul,pow_mul]
  rw [digit,digit,digit,div_mul_div_comm,PNat.mul_coe,Nat.cast_mul,identity]

def amplitude (a : ℕ+) (p : Mode N) (i : Axis) : ℂ :=
  digit a (p (Prediction.d N i)) *
    (∏ j, digit a (p (Prediction.d N j)) * digit a (p (-Prediction.d N j)))^2 / a.val

lemma amplitude_eq (a : ℕ+) (M : Shape) (p : Mode (fine a M)) (i : Axis) :
    amplitude a p i = symbol a M p i := by
  simp only [amplitude,symbol,Cells.factor,Wave.A,Wave.R,wave,Fin.sum_univ_eq_sum_range,digit]

lemma amplitude_one (p : Mode M) (i : Axis) : amplitude 1 p i = 1 := by
  simp [amplitude,digit]

lemma amp_mul (s : Stretch a N M) (b : ℕ+) (p : Mode N) (i : Axis) :
    amplitude a p i * amplitude b (s.down p) i = amplitude (a*b) p i := by
  have neg (j) : s.down p (-Prediction.d M j) = p (-Prediction.d N j)^a.val := by
    rw [AddChar.map_neg_eq_inv,s.read,AddChar.map_neg_eq_inv,inv_pow]
  unfold amplitude
  rw [div_mul_div_comm,mul_mul_mul_comm,← mul_pow,← prod_mul_distrib,
    PNat.mul_coe,Nat.cast_mul,s.read,multiply]
  congr 3
  refine prod_congr rfl fun j _ => ?_
  rw [s.read,neg,mul_mul_mul_comm,multiply,multiply]

lemma amp_one_step (s : Stretch a N M) (p : Mode N) (i : Axis) :
    amplitude a p i * k p i =
      ((wave p).A a.val (Prediction.d N) / (a.val:ℂ)^2) * k (s.down p) i := by
  have e := s.shape
  subst N
  rw [eq_fixed s,amplitude_eq]
  exact gradient_mode _ _ _ _

end Stretch

end
end YMCS.Torus.Schur
