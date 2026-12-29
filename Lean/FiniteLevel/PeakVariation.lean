import PeakStrip
/-!
# Oscillation of neighboring averaged links from overlap of the two averaging boxes
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Peak

variable {ι R : Type} [Fintype ι] [NormedDivisionRing R] [NormedAlgebra ℝ R]
  {h s d : ℝ} {U A B V : R}


variable (p q : Law ι)

def variation := ∑ i, |p.w i - q.w i|

theorem avg_vary (Z : ι → R) (a : ∀ i, ‖Z i - 1‖ ≤ h) :
    ‖p.avg Z - q.avg Z‖ ≤ variation p q * h := by
  have e : p.avg Z - q.avg Z = ∑ i, (p.w i-q.w i) • (Z i - 1) := by
    simp only [sub_smul,smul_sub,sum_sub_distrib,Law.avg,← Finset.sum_smul,p.one,q.one]
    abel
  rw [e,variation,sum_mul]
  apply (norm_sum_le _ _).trans
  exact sum_le_sum fun i _ => by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (a i) (abs_nonneg _)

theorem oscillation (Z : ι → R) (a : ∀ i, ‖Z i - 1‖ ≤ h) (X Y : R)
    (b : ‖X-p.avg Z‖ ≤ d) (c : ‖Y-q.avg Z‖ ≤ d) :
    ‖X-Y‖ ≤ 2*d + variation p q * h := by
  rw [norm_sub_rev] at c
  linarith only [b,c,avg_vary p q Z a,norm_sub_le_norm_sub_add_norm_sub X (p.avg Z) Y,
    norm_sub_le_norm_sub_add_norm_sub (p.avg Z) (q.avg Z) Y]

def boxLaw (s : Finset ι) (a : s.Nonempty) : Law ι where
  w i := if i ∈ s then (s.card:ℝ)⁻¹ else 0
  pos i := by split <;> positivity
  one := by
    have f : (s.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr a)).ne'
    simp [sum_ite_mem, f]

theorem boxes (x y : Finset ι) (a : x.Nonempty) (b : y.Nonempty) (eq : y.card=x.card) :
    variation (boxLaw x a) (boxLaw y b) =
      (((x \ y).card:ℝ) + ((y \ x).card:ℝ)) * (x.card:ℝ)⁻¹ := by
  have e (i : ι) :
      |(boxLaw x a).w i - (boxLaw y b).w i| =
        (if i ∈ x \ y then (x.card:ℝ)⁻¹ else 0) +
        (if i ∈ y \ x then (x.card:ℝ)⁻¹ else 0) := by
    by_cases u : i ∈ x <;> by_cases v : i ∈ y <;>
      simp [boxLaw,eq,u,v,abs_of_nonneg]
  unfold variation
  simp_rw [e]
  rw [sum_add_distrib,add_mul]
  congr 1 <;> simp [-mem_sdiff,sum_ite_mem]

#print axioms avg_vary
#print axioms oscillation
#print axioms boxes

end YMCS.Peak
