import CurlMoment
/-!
# Coordinate characters on the project torus, including one-site factors
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open ProbabilityTheory
open scoped RealInnerProductSpace
variable {v w : Rows} {c d : Color} {t u : ℕ}

open Torus
variable {L : ℕ+}
abbrev Point (L : ℕ+) := Site (Torus.cube L)

def stepVec (L : ℕ+) (a : Axis) : Point L := Pi.single a 1
def alongZ (L : ℕ+) (t : ℕ) : Point L := t • stepVec L 2
def pitch (i j k : ℕ) : Axis → ℕ := ![i,j,k]

lemma mod_pow (p : 0 < N) (k n : ℕ) :
    phase N k ^ (n%N) = phase N k ^ n := by
  calc
    _ = phase N k ^ (n%N + N*(n/N)) := by
      rw [pow_add,pow_mul,phase_period p,one_pow,mul_one]
    _ = _ := by rw [Nat.mod_add_div]

def tone (L : ℕ+) (r : Axis → ℕ) : Cells.Mode (Torus.cube L) where
  toFun x := ∏ a, phase L (r a) ^ (x a).val
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    rw [Pi.add_apply,ZMod.val_add,← pow_add]
    exact mod_pow L.prop _ _

lemma tone_step (L : ℕ+) (r : Axis → ℕ) (a : Axis) :
    tone L r (stepVec L a) = phase L (r a) := by
  change ∏ b, phase L (r b) ^ ((stepVec L a) b).val = _
  rw [prod_eq_single_of_mem a (mem_univ _)]
  · rw [stepVec,Pi.single_eq_same]
    have h := mod_pow L.prop (r a) 1
    rw [← Nat.cast_one,ZMod.val_natCast]
    exact h.trans (pow_one _)
  intro b _ hb
  simp [stepVec,Pi.single_eq_of_ne hb]

lemma tone_back (L : ℕ+) (r : Axis → ℕ) (a : Axis) :
    tone L r (-stepVec L a) = conj (phase L (r a)) := by
  have h := (tone L r).map_add_eq_mul (stepVec L a) (-stepVec L a)
  rw [add_neg_cancel,AddChar.map_zero_eq_one,tone_step] at h
  exact mul_left_cancel₀ (show phase L (r a) ≠ 0 from Complex.exp_ne_zero _)
    (h.symm.trans (unit _ _).symm)

lemma tone_axis (L : ℕ+) (i j k t : ℕ) :
    tone L (pitch i j k) (alongZ L t) = phase L k ^ t := by
  induction t with
  | zero => simp [alongZ]
  | succ n ih =>
    unfold alongZ at *
    rw [succ_nsmul,AddChar.map_add_eq_mul,ih,tone_step,pow_succ]
    rfl

#print axioms mod_pow
#print axioms tone_step
#print axioms tone_back
#print axioms tone_axis

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
