import DisplacementRows

open Filter Finset Topology
open scoped Classical
namespace YMCS.ClassicalTail
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution Evaluation Degrees ImplicitRows
variable {I J Y : Type} [PseudoMetricSpace Y] [Finite Y]
    (p : I → Y) (q : J → Y) {r : ℝ} (hr : 0 ≤ r)
    {d K C ρ ε : ℝ}

variable {X Z : I → Series J} {T : J → Series J}
  {N U : I → Series (I ⊕ J)}


structure Pair (p : I → Y) (q : J → Y) (hr : 0 ≤ r) (d K : ℝ)
    (N U : I → Series (I ⊕ J)) (T : J → Series J) (X Z : I → Series J) : Prop where
  full : Stationary (N+U) T X
  base : Stationary N T Z
  shifted : Rows p q hr (2*d) X
  unshifted : Rows p q hr (2*d) Z
  close : Rows p q hr (2*K) (X-Z)

theorem compare [Fintype I] (n : Rows p (Sum.elim p q) hr d N)
    (v : Rows p (Sum.elim p q) hr K U) (b : Rows q q hr (1/2) T)
    (k : 0 ≤ K) (e : K ≤ d) (h : 2*d ≤ 1/8) :
    ∃ X Z, Pair p q hr d K N U T X Z := by
  have a : Rows p (Sum.elim p q) hr (2*d) (N+U) :=
    fun i => (addCost _ _ _).trans ((add_le_add (n i) (v i)).trans (by linarith))
  obtain ⟨X,x,f⟩ := find _ _ _ a h b
  obtain ⟨Z,z,g⟩ := find _ _ _ n (by linarith) b
  refine ⟨X,Z,f,g,x,fun i => (z i).trans (by linarith),?_⟩
  intro j
  let D := fun i => cost (w q hr {p i}) ((X-Z) i)
  obtain ⟨i,_,t⟩ := exists_max_image univ D ⟨j,mem_univ j⟩
  have c : Rows p q hr (D i) (X-Z) := fun w => t w (mem_univ _)
  have d₀ := perturb _ _ _ n (by linarith) v b (fun i => (x i).trans (by linarith))
    f (fun i => (z i).trans (by linarith)) g (SpatialCost.nonneg _ _) c i
  change D i ≤ K + D i / 4 at d₀
  exact (c j).trans (by linarith)

end
end YMCS.ClassicalTail
