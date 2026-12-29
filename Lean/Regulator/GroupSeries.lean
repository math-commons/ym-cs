import CenteredSeries

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open scoped Classical
noncomputable section

variable {X J Z I K L : Type*} [Fintype I] [Fintype K]

def group (b : I → K) (T : X → Series J) (h : ∀ i, ‖T i‖ ≤ 1) :
    (I → Series X) →+ (K → Series J) where
  toFun F y := ∑ i ∈ univ.filter (fun i => b i = y), pull T h (F i)
  map_zero' := by ext y; simp
  map_add' := by intro F G; ext y; simp [sum_add_distrib]

theorem collapse (b : I → K) (c : K → L) (G : I → Series Z) (y : L) :
    ∑ j ∈ univ.filter (fun j => c j = y), ∑ i ∈ univ.filter (fun i => b i = j), G i =
      ∑ i ∈ univ.filter (fun i => c (b i) = y), G i := by
  rw [← sum_fiberwise _ b, sum_filter]
  apply sum_congr rfl
  intro j _
  rw [filter_filter]
  split
  · next e =>
    apply sum_congr _ (fun _ _ => rfl)
    ext i
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨h.symm ▸ e,h⟩,fun h => h.2⟩
  · next e =>
    symm
    apply sum_eq_zero
    intro i hi
    obtain ⟨_,he,hj⟩ := mem_filter.mp hi
    exact (e (hj ▸ he)).elim

theorem twice (b : I → K) (c : K → L)
    (T : X → Series J) (h : ∀ i, ‖T i‖ ≤ 1) (S : J → Series Z) (k : ∀ i, ‖S i‖ ≤ 1)
    (F : I → Series X) :
    group c S k (group b T h F) =
      group (c ∘ b) (fun i => subst (T i) S) (fits T h S k) F := by
  funext y
  simp only [group,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,together]
  exact collapse b c _ y

theorem diag (F : I → Series X) (h : ∀ i, trim (F i) = F i) :
    group id variableRow oneRow F = F := by
  funext y
  change (∑ i ∈ univ.filter (fun i => i = y), pull variableRow oneRow (F i)) = F y
  rw [sum_eq_single_of_mem y (by simp)]
  · change trim (subst (F y) variableRow) = F y
    rw [identity,h]
  · intro i hi hn
    exact (hn (mem_filter.mp hi).2).elim

end
end YMCS.AnalyticHistory
