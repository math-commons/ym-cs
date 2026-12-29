import RealOrbits

namespace YMCS.Ward
open Finset Metric
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

namespace Scalar
variable {X J L : Type*} [Fintype X] (F : Series X)

open Filter
open scoped Topology
def basis (i : X) (j : X) : ℝ := if i = j then 1 else 0

omit [Fintype X] in
lemma slots_sum (m : X →₀ ℕ) : ∑ z ∈ slots m, Finsupp.single z.1 1 = m := by
  simp [slots,sum_sigma]
  exact Finsupp.sum_single m

omit [Fintype X] in
lemma singleton (i : X) : slots (Finsupp.single i 1) = {⟨i,0⟩} := by
  ext z
  rcases z with ⟨j,k⟩
  by_cases h : i = j
  · subst j; simp [slots]
  · simp [slots,Ne.symm h]

omit [Fintype X] in
lemma origin : value F 0 = entry 0 F := by
  rw [value,tsum_eq_single 0]
  · simp [slots]
  · intro m hm
    obtain ⟨z,hz⟩ : (slots m).Nonempty := by
      by_contra! e
      have a := slots_sum m
      rw [e,sum_empty] at a
      exact hm a.symm
    rw [prod_eq_zero hz (by simp),mul_zero]

theorem linear (i : X) : jetC F 1 (basis i) = entry (Finsupp.single i 1) F := by
  rw [jetC,form,sum_eq_single_of_mem (Finsupp.single i 1)
    (by simpa [singleton] using contains (Finsupp.single i 1))]
  · simp [singleton,cast,basis]
  · intro m _ hm
    split
    · next h =>
      obtain ⟨z,hz⟩ := card_eq_one.mp h
      have e := slots_sum m
      rw [hz,sum_singleton] at e
      have ne : i ≠ z.1 := fun eq => hm (eq.symm ▸ e.symm)
      simp [hz,cast,basis,ne]
    · rfl

lemma zeroJet (A : X → Series J) (h : value F 0 = 0) : jet F A 0 = 0 := by
  rw [origin] at h
  refine (finite F A 0).unique (hasSum_zero.congr_fun ?_)
  intro m
  rw [homogeneous]
  split
  · next e =>
    have a := slots_sum m
    rw [card_eq_zero.mp e,sum_empty] at a
    subst m
    rw [block,h,atom,AddMonoidAlgebra.single_zero,UniformSpace.Completion.coe_zero,zero_mul]
  · rfl

end Scalar

end
end YMCS.Ward
