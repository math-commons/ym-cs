import CurlFrequencies
import SlopeSymbol
/-!
# Antiperiodic spinor modes on the cubic regulator

Multiplying every ordinary character by one common half-frequency
implements the three twists. This includes a side of length one.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Bloch
open YMCS.Torus YMCS.Terminal.Band
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
variable {L : ℕ+}

def cis (a : ℝ) := Complex.exp ((a : ℂ) * Complex.I)
def rho (L : ℕ+) := cis (Real.pi / L)
def twist (x : Point L) : ℂ := ∏ i, rho L ^ (x i).val
def ket (r : Grid L) (x : Point L) := twist x * charOf r x
def bra (r : Grid L) (x : Point L) := (twist x)⁻¹ * charOf r (-x)
def q (r : Grid L) : Triple := fun i => (1 + 2 * (pitchOf r i : ℝ)) * Real.pi / L

lemma rho_period (L : ℕ+) : rho L ^ L.val = -1 := by
  rw [rho,cis,← Complex.exp_nat_mul,← Complex.exp_pi_mul_I]
  congr 1
  push_cast
  have h : (L:ℂ) ≠ 0 := by exact_mod_cast L.prop.ne'
  field_simp

lemma cis_q (r : Grid L) (i : Axis) : cis (q r i) = rho L * phase L (pitchOf r i) := by
  unfold q rho cis phase YMCS.Marked.FiniteLevel.FiveBox.Momentum.angle
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma twist_ne (x : Point L) : twist x ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (Complex.exp_ne_zero _)

lemma twist_step (x : Point L) (i : Axis) :
    seam x i * twist (Torus.step x i) = twist x * rho L := by
  have w (j : Axis) (h : j ≠ i) : Torus.step x i j = x j := by
    simp [Torus.step,Pi.single_eq_of_ne h]
  unfold twist
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => rho L ^ (x j).val)
    (mem_univ i)]
  have t : (∏ j ∈ univ.erase i, rho L ^ (Torus.step x i j).val) =
      ∏ j ∈ univ.erase i, rho L ^ (x j).val :=
    prod_congr rfl fun j h => by rw [w j (mem_erase.mp h).1]
  rw [t,← mul_assoc,mul_right_comm (rho L ^ (x i).val),← pow_succ]
  congr 1
  have v : (Torus.step x i i).val = ((x i).val + 1) % L.val := by
    rw [Torus.step,Pi.add_apply,Pi.single_eq_same]
    have e : x i + 1 = (((x i).val + 1 : ℕ) : ZMod (Torus.cube L i).val) := by simp
    rw [e,ZMod.val_natCast]
    rfl
  rw [v]
  change (if (x i).val + 1 = L.val then (-1:ℂ) else 1) * _ = _
  split
  · rename_i h
    rw [h,Nat.mod_self,pow_zero,mul_one,rho_period]
  · rename_i h
    have b : (x i).val < L.val := (x i).val_lt
    rw [Nat.mod_eq_of_lt (by omega),one_mul]

theorem ket_step (r : Grid L) (x : Point L) (i : Axis) :
    seam x i * ket r (Torus.step x i) = cis (q r i) * ket r x := by
  rw [ket,← mul_assoc,twist_step,ket,cis_q]
  change twist x * rho L * charOf r (x + stepVec L i) = _
  rw [AddChar.map_add_eq_mul,show charOf r (stepVec L i) = _ from tone_step _ _ _]
  ring

theorem same_site (r s : Grid L) (x : Point L) :
    bra r x * ket s x = charOf r (-x) * charOf s x := by
  unfold bra ket
  rw [mul_mul_mul_comm,inv_mul_cancel₀ (twist_ne x),one_mul]

theorem complete (x y : Point L) :
    ∑ r : Grid L, ket r x * bra r y = if x = y then (L:ℂ)^3 else 0 := by
  simp only [ket,bra,mul_mul_mul_comm (twist x) _ (twist y)⁻¹,
    ← AddChar.map_add_eq_mul,← mul_sum,all_tones,← sub_eq_add_neg,sub_eq_zero]
  split
  · subst y
    rw [mul_inv_cancel₀ (twist_ne x),one_mul]
  · rw [mul_zero]

#print axioms ket_step
#print axioms same_site
#print axioms complete
end YMCS.Curvature.Block.Wilson.Bloch
end
