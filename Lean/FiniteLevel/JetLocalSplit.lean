import JetLocalSum
/-!
# Odd and even bulk coefficients from two opposite perturbations
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type} (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (v : α → ℂ) (X : ι → Colour.Triple)

def bulk := ∑' a, letter V P v X a
def low (d : ℕ) := ∑' a, if V.p a = d then letter V P v X a else 0
def rest (d : ℕ) := ∑' a, if d ≤ V.p a then letter V P v X a else 0

lemma reflect (d : ℕ) : low V P v (-X) d = (-1:ℂ)^d * low V P v X d := by
  rw [low,low,← tsum_mul_left]
  refine tsum_congr fun a => ?_
  by_cases h : V.p a = d
  · have e : (-1:ℝ)^(V.d a) = (-1:ℝ)^d := by
      rcases V.extra a with t|t <;> simp [t,h,pow_add]
    simp only [if_pos h,letter,Input.term,Pi.neg_apply,Input.clip_neg,V.odd,prod_neg,card_univ,
      Fintype.card_fin,e,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_neg,Complex.ofReal_one]
    ring
  simp [h]

lemma pulse.neg {S : Finset ι} (h : pulse S X) : pulse S (-X) := by
  constructor
  · intro i
    simpa using h.1 i
  intro i hi
  simp [h.2 i hi]

variable [LinearOrder ι] {S : Finset ι} (h : pulse S X)
    (hv : ∀ a, ‖v a‖ ≤ 1) (row : Row V P)
include h hv row

lemma step (d : ℕ) : rest V P v X d - rest V P v X (d+1) = low V P v X d := by
  have b := fun n => (absolute V P v X h hv row n).1
  rw [rest,rest,← (b d).tsum_sub (b (d+1)),low]
  refine tsum_congr fun a => ?_
  split_ifs <;> first | omega | abel

theorem expand : bulk V P v X =
    low V P v X 1 + low V P v X 2 + low V P v X 3 + rest V P v X 4 := by
  have b : bulk V P v X = rest V P v X 1 := by simp [rest,bulk,V.pos]
  rw [b,← step V P v X h hv row 1,← step V P v X h hv row 2,← step V P v X h hv row 3]
  norm_num

#print axioms expand
end YMCS.Curvature.Jet.Sparse
end
