import LoopTimeRankOne
/-!
# Finite thermal model with commuting coordinate probes and exact rank d
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Example
variable {d : ℕ}

abbrev Mat (d : ℕ) := Matrix (Fin (d+1)) (Fin (d+1)) ℂ

def mean (d : ℕ) : Mat d := Matrix.of fun _ _ => ((d:ℂ) + 1)⁻¹
def P (d : ℕ) : Mat d := 1 - mean d

lemma rate_ne (d : ℕ) : (d:ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero d)

lemma mean_sq (d : ℕ) : mean d * mean d = mean d := by
  ext j k
  simp [mean,Matrix.mul_apply]
  field_simp [rate_ne]

lemma projected (d : ℕ) : P d * P d = P d := by
  rw [P,sub_mul,mul_sub,mul_sub,mean_sq,mul_one,one_mul,mul_one,sub_self,sub_zero]

lemma symmetric (d : ℕ) : (P d)ᴴ = P d := by
  simp only [P,conjTranspose_sub,conjTranspose_one]
  congr 1
  ext i j
  simp [mean]

lemma positive (d : ℕ) : (P d).PosSemidef := by
  simpa only [symmetric,projected] using posSemidef_conjTranspose_mul_self (P d)

lemma powers (d n : ℕ) : P d ^ (n+1) = P d := by
  induction n with
  | zero => exact pow_one _
  | succ _ h => rw [pow_succ,h,projected]

lemma thermal (d n : ℕ) : Matrix.trace (P d ^ (n+1)) = d := by
  rw [powers,P,Matrix.trace_sub,Matrix.trace_one]
  simp [mean,Matrix.trace]
  field_simp [rate_ne]
  ring

end Example

#print axioms Example.mean_sq
#print axioms Example.projected
#print axioms Example.symmetric
#print axioms Example.positive
#print axioms Example.powers
#print axioms Example.thermal

end YMCS.Torus.WilsonLoop.Time
