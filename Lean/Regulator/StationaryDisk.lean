import SeriesIteration

open Filter Finset Topology
open scoped Classical NNReal
namespace YMCS.ImplicitRows
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution Evaluation
variable {I J Y : Type} [PseudoMetricSpace Y] [Finite Y]
    (p : I → Y) (q : J → Y) {r : ℝ} (hr : 0 ≤ r)
    (A : I → Series J) (N : I → Series (I ⊕ J)) (T : J → Series J)

theorem solve [Fintype I] (u : Small p q hr A N T) :
    ∃ X, Rows p q hr (1/2) X ∧ step A N T X = X := by
  let S := {X : I → Series J | Rows p q hr (1/2) X}
  let F := step A N T
  have c : IsComplete S := (closed p q hr).isComplete
  have m : Set.MapsTo F S S := fun _ h => inside u h
  have t : ContractingWith (1/2:ℝ≥0) (m.restrict F S S) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact contracts u x.property y.property
  have z : (0 : I → Series J) ∈ S := fun _ => (zeroCost _).le.trans (by norm_num)
  obtain ⟨X,h,e,_⟩ := ContractingWith.exists_fixedPoint' c m t z (edist_ne_top _ _)
  exact ⟨X,h,e⟩

def readAt {K : Type} (u : K → ℂ) (F : Series K) : ℂ :=
  ∑' m, Occurrence.power u m * entry m F

lemma read_eq {K : Type} (u : K → ℂ) (h : ∀ i, ‖u i‖ ≤ 1) (F : Series K) :
    readAt u F = evaluate (Occurrence.character u h) F := rfl

lemma read_const {K : Type} (u : K → ℂ) (h : ∀ i, ‖u i‖ ≤ 1) (F : Series K) :
    readAt u F = evaluate (Occurrence.character (fun _ : Empty => 0) (by simp))
      (subst F (fun i => atom 0 (u i))) := by
  rw [read_eq u h]
  symm
  refine AbsoluteComposition.eval (fun _ => ()) (le_rfl : (0:ℝ) ≤ 0) Set.univ (fun _ => ()) F _
    (fun _ => Set.mem_univ _) ?_ _ _ ?_
  · intro i
    rw [flat,norm_atom]; exact h i
  intro i
  rw [Occurrence.point]
  exact (basis_eval _ _ _).trans (by simp [Evaluation.Value.zero])

theorem read_lip {K : Type} (F : Series K) {u v : K → ℂ}
    (hu : ∀ i, ‖u i‖ ≤ 1/2) (hv : ∀ i, ‖v i‖ ≤ 1/2)
    {d : ℝ} (e : 0 ≤ d) (w : ∀ i, ‖u i-v i‖ ≤ d) :
    ‖readAt u F - readAt v F‖ ≤ ‖F‖ * (2*d) := by
  rw [read_const u (fun i => (hu i).trans (by norm_num)),
    read_const v (fun i => (hv i).trans (by norm_num)),← map_sub]
  refine (contract _ _).trans (norm_variation F _ _ ?_ ?_ e ?_)
  · intro i; rw [norm_atom]; exact hu i
  · intro i; rw [norm_atom]; exact hv i
  intro i
  rw [OutputRow.atom_diff,norm_atom]
  exact w i

end
end YMCS.ImplicitRows
