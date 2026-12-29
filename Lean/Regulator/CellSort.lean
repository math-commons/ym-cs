import CellWord
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

namespace Chart
open Strip
variable {r j k : ℕ} {d e : Axis}

open Vacuum.Forest.Coupling Vacuum.Comparison
variable {β : ℝ} {K : ℤ} {s a b : ℕ} {f : Probe}


open YMCS.StripPrice.Cut

open Vacuum.Forest
variable {N D H : Shape}

lemma sort3 (N : Shape) :
    ∃ p : Perm, (N (p 1)).val ≤ (N (p 0)).val ∧ (N (p 0)).val ≤ (N (p 2)).val := by
  let a := (N 0).val
  let b := (N 1).val
  let c := (N 2).val
  by_cases h : a ≤ b
  · by_cases k : b ≤ c
    · exact ⟨Equiv.swap 0 1,h,k⟩
    by_cases l : a ≤ c
    · exact ⟨first * second,l,le_of_not_ge k⟩
    exact ⟨second,le_of_not_ge l,h⟩
  by_cases k : a ≤ c
  · exact ⟨1,le_of_not_ge h,k⟩
  by_cases l : b ≤ c
  · exact ⟨first,l,le_of_not_ge k⟩
  exact ⟨second * first,le_of_not_ge l,le_of_not_ge h⟩

lemma len (x : ℕ+) : length x.val = x := PNat.eq (max_eq_right x.property)

lemma sorted (h : Tall (2*(r+1)) N) :
    ∃ s a b : ℕ, ∃ p : Perm, 2*(r+1) ≤ b ∧ b ≤ a ∧ a ≤ s ∧
      N = dim s a b ∘ p := by
  obtain ⟨p,x,y⟩ := sort3 N
  let s := (N (p 2)).val
  let a := (N (p 0)).val
  let b := (N (p 1)).val
  refine ⟨s,a,b,p.symm,h _,x,y,?_⟩
  funext i
  obtain ⟨j,rfl⟩ := p.surjective i
  rw [Function.comp_apply,p.symm_apply_apply]
  fin_cases j <;> exact (len _).symm

end Chart

end Bridge

end
end YMCS.Torus
