import CellWindow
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

namespace Strip
open WilsonSlice TimeCycle
variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G]
  [Group G] [MeasurableSpace G] {ν : Measure G} {m n : ℕ}
  (W : Open X G J ν)


open scoped Matrix.Norms.Operator
attribute [local instance] mENorm

namespace Gate
variable {W} (T : Gate W I)

variable [Group X] [MeasurableSpace X] [CompactSpace X] [CompactSpace G]
    [IsTopologicalGroup X] [IsTopologicalGroup G] [BorelSpace X] [BorelSpace G]
    [SecondCountableTopology X] [SecondCountableTopology G]
    {μ : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.IsHaarMeasure] [ν.IsHaarMeasure]

variable [DecidableEq I] {r : ℕ}

theorem pairs (f : Mask (Patch X G r)) (i n : ℕ) (hi : 0 < i)
    (hn : n+1 = 2*i*(r+1)) :
    ∃ g : Mask (Patch X G n),
      T.value μ g = ((T.value μ f)ᴴ * T.value μ f)^i ∧
      ∀ a, g.f a = ∏ j ∈ range i, piece f a j := by
  induction i generalizing n with
  | zero => omega
  | succ i ih =>
    by_cases p : i = 0
    · subst i
      have e : n = r+1+r := by omega
      refine ⟨concat e f (reverse f),?_,?_⟩
      · rw [T.join,T.reverse_value,pow_one]
      intro a
      simp only [prod_range_one,concat_eq,reverse,Mask.pull,piece,match_left,
        match_right,mul_zero,zero_mul,zero_add,one_mul]
    let m := 2*i*(r+1)-1
    have d : m+1 = 2*i*(r+1) := Nat.sub_add_cancel (by nlinarith [show 0 < i by omega])
    obtain ⟨g,u,v⟩ := ih m (by omega) d
    have e : n = m+1+(r+1+r) := by nlinarith
    have h : r+1+r = r+1+r := rfl
    refine ⟨concat e g (concat h f (reverse f)),?_,?_⟩
    · rw [T.join,T.join,T.reverse_value,u,pow_succ']
    intro a
    rw [concat_eq,concat_eq,v,prod_range_succ]
    congr 1
    · refine prod_congr rfl fun j w => first_piece e f a j ?_
      rw [d]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (mem_range.mp w))
    simp only [piece,reverse,Mask.pull,match_right,match_left]
    rw [cut_crop _ _ _ (by omega),cut_crop _ _ _ (by omega)]
    simp only [add_zero,d,add_mul,one_mul]

end Gate

end Strip

end Bridge

end
end YMCS.Torus
