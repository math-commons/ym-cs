import CapThermal
/-!
# Sesquilinear reflection estimate for arbitrary continuous complex insertions
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}


variable {Y I : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [Fintype I] {μ : Measure Y} [IsFiniteMeasure μ]

def vectorEntry (μ : Measure Y) (p : Y → ℂ) (f : Y → ℂ) :=
  ∫ x, p x * (f x : ℂ) ∂μ

lemma average_entries (μ : Measure Y) [IsFiniteMeasure μ] (p : I → Y → ℂ)
    (c : ∀ i, Continuous (p i)) {f g : Y → ℂ} (h : Continuous f) (v : Continuous g) :
    (∫ u, ∫ w, (∑ i, conj (p i w) * p i u) * ((f u : ℂ) * conj (g w : ℂ)) ∂μ ∂μ)
      = ∑ i, vectorEntry μ (p i) f * conj (vectorEntry μ (p i) g) := by
  let a := fun i u => p i u * (f u : ℂ)
  let b := fun i w => conj (p i w * (g w : ℂ))
  have ca (i) : Continuous (a i) := (c i).mul h
  have cb (i) : Continuous (b i) :=
    Complex.continuous_conj.comp ((c i).mul v)
  have t (u w : Y) : (∑ i, conj (p i w) * p i u) * ((f u : ℂ) * conj (g w : ℂ)) =
      ∑ i, a i u * b i w := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [a,b,map_mul]
    ring
  have r (u : Y) : (∫ w, ∑ i, a i u * b i w ∂μ) =
      ∑ i, a i u * ∫ w, b i w ∂μ := by
    rw [integral_finsetSum]
    · simp only [integral_const_mul]
    · exact fun i _ => ((cb i).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  simp_rw [t,r]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [integral_mul_const]
    unfold vectorEntry a b
    rw [integral_conj]
  · exact fun i _ => ((ca i).integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const _


namespace Cut

variable (c : Cut N)
def sesqui (B : Field N) (k : ℤ) (f g : Field N → ℂ) :=
  ∫ U, ∫ V, determinant k (c.paste B U V) * ((f U:ℂ) * conj (g V:ℂ)) ∂prior N ∂prior N

theorem complex_arithmetic (B : Field N) (k : ℤ) {f g : Field N → ℂ}
    (h : Continuous f) (v : Continuous g) :
    2 * ‖c.sesqui B k f g‖ ≤ (c.sesqui B k f f).re + (c.sesqui B k g g).re ∧
    0 ≤ (c.sesqui B k f f).re ∧ 0 ≤ (c.sesqui B k g g).re := by
  obtain ⟨J,u,p,q,t⟩ := c.expansion B k
  let a := fun (l : Field N → ℂ) i => vectorEntry (prior N) (p i) l
  have e {l m : Field N → ℂ} (x : Continuous l) (y : Continuous m) :
      c.sesqui B k l m = dot (a l) (a m) := by
    unfold sesqui
    simp only at t
    simp_rw [t]
    exact average_entries _ _ q x y
  rw [e h v,e h h,e v v]
  exact ⟨dot_bound _ _,dot_positive _,dot_positive _⟩

end Cut

end SiteCut

#print axioms SiteCut.average_entries
#print axioms SiteCut.Cut.complex_arithmetic

end FiveBox
end YMCS.Marked.FiniteLevel
