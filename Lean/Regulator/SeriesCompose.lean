import SeriesMap

open Finset
namespace YMCS.AbsoluteComposition
open AbsoluteSeries SpatialCost UniformSpace
open scoped Classical
noncomputable section

variable {X J Z : Type*} (T : X → Series J) (h : ∀ i, ‖T i‖ ≤ 1)

variable (S : J → Series Z) (k : ∀ i, ‖S i‖ ≤ 1)

include h k

lemma fits (i : X) : ‖subst (T i) S‖ ≤ 1 := ((exists_action S k _).2).trans (h _)

lemma twice (m : X →₀ ℕ) (c : ℂ) :
    applyRows S k (applyRows T h (atom m c)) =
      applyRows (fun i => subst (T i) S) (fits T h S k) (atom m c) := by
  rw [on_block,map_mul,map_prod,on_block _ (fits T h S k),show applyRows S k (atom 0 c) =
    atom 0 c from on_const S k c]
  rfl

/-- Two absolute substitutions are a single interval map on the
original coefficients. No truncation or radius change in the middle. -/
theorem compose (F : Series X) :
    subst (subst F T) S = subst F (fun i => subst (T i) S) := by
  have a := ((reconstruct F).map (applyRows T h) (continuous_applyRows T h)).map
    (applyRows S k) (continuous_applyRows S k)
  have b := (reconstruct F).map (applyRows (fun i => subst (T i) S) (fits T h S k))
    (continuous_applyRows _ _)
  exact a.unique (b.congr_fun fun i => (twice T h S k i _))

omit h k

def variableRow (i : X) : Series X := atom (Finsupp.single i 1) 1

lemma oneRow (i : X) : ‖variableRow i‖ ≤ 1 := by
  rw [variableRow,norm_atom,norm_one]

lemma readsRow (i : X) : subst (variableRow i) T = T i := by
  rw [variableRow,acts,Finsupp.prod_single_index (by simp),pow_one,
    atom,← AddMonoidAlgebra.one_def,Completion.coe_one,one_mul]


lemma prod_row (m : X →₀ ℕ) (z : ℂ) :
    subst (atom m z) variableRow = atom m z := by
  have aux (s : Finset (Σ _ : X, ℕ)) : ∏ i ∈ s, variableRow i.1 =
      atom (∑ i ∈ s, Finsupp.single i.1 1) 1 := by
    induction s using Finset.induction_on with
    | empty => rw [prod_empty,sum_empty,atom,← AddMonoidAlgebra.one_def,Completion.coe_one]
    | @insert a s ha ih =>
      rw [prod_insert ha,sum_insert ha,ih,variableRow,atom_mul,one_mul]
  have he : ∑ i ∈ slots m, Finsupp.single i.1 1 = m := by
    simp [slots,sum_sigma]
    exact Finsupp.sum_single m
  rw [acts,← word,aux,he,atom_mul,zero_add,mul_one]

theorem identity (F : Series X) : subst F variableRow = F := by
  have a := (reconstruct F).map (action variableRow oneRow) (continuous_action _ _)
  exact a.unique ((reconstruct F).congr_fun fun m => prod_row m _)

end
end YMCS.AbsoluteComposition
