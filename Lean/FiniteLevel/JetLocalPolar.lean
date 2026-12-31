import JetLocalRead
/-!
# Separating the quadratic and quartic parts of grade two

Use the same perturbation at half amplitude. Both evaluations are
made in the unit box. The result selects exactly the quadratic letters.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type} (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (v : α → ℂ) (X : ι → Colour.Triple)

def half (X : ι → Colour.Triple) := (1/2:ℝ) • X

lemma half_pulse {S : Finset ι} (h : pulse S X) : pulse S (half X) := by
  constructor
  · intro i
    rw [half,Pi.smul_apply,norm_smul]
    exact mul_le_one₀ (by norm_num) (norm_nonneg _) (h.1 i)
  intro i hi
  simp [half,h.2 i hi]

def scalesHalf := ∀ a j x, V.coord a j ((1/2:ℝ) • x) = (1/2:ℝ) * V.coord a j x

lemma halve {S : Finset ι} (h : pulse S X) (u : scalesHalf V) (a : α) :
    letter V P v (half X) a = (1/2:ℂ)^V.d a * letter V P v X a := by
  simp only [letter,Input.term,clip_eq P (half X) (half_pulse X h),clip_eq P X h]
  unfold scalesHalf at u
  simp only [half,Pi.smul_apply,u,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

def quadratic := ∑' a, if V.p a = 2 ∧ V.d a = 2 then letter V P v X a else 0

variable [LinearOrder ι] {S : Finset ι} (h : pulse S X)
    (hv : ∀ a, ‖v a‖ ≤ 1) (row : Row V P)
include h hv row

lemma low_sum (d : ℕ) : Summable (fun a => if V.p a = d then letter V P v X a else 0) := by
  have w := (absolute V P v X h hv row d).1.sub (absolute V P v X h hv row (d+1)).1
  refine w.congr (fun a => ?_)
  split_ifs <;> first | omega | abel

theorem quadratic_only (u : scalesHalf V) :
    16 * low V P v (half X) 2 - low V P v X 2 = 3 * quadratic V P v X := by
  have b := low_sum V P v (half X) (half_pulse X h) hv row 2
  rw [low,low,quadratic,← tsum_mul_left,← (b.mul_left 16).tsum_sub (low_sum V P v X h hv row 2),
    ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [halve V P v X h u]
  have p := V.extra a
  by_cases e : V.p a = 2
  · rw [e] at p
    rcases p with t|t <;> norm_num [e,t] <;> ring
  simp [e]

#print axioms quadratic_only
end YMCS.Curvature.Jet.Sparse
end
