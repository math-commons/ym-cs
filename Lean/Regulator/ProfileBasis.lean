import ProfileSum
/-! A coordinate system with uniformly summable shells. -/
set_option autoImplicit false
open Filter Topology Finset Metric Real
open scoped Classical ContDiff
noncomputable section
namespace YMCS.Variation
variable {I J : Type} {X : I → Type} [∀ i, PseudoMetricSpace (X i)]
    {A B C : ∀ i, Set (X i)} {f g h : I → ℝ} {r s K L : ℝ}
variable {Y : I → Type} {p : ∀ i, Y i → X i} {F G : ∀ i, Y i → ℝ}
variable {E : I → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, Fintype (Y i)] [∀ i, Finite (X i)]
    {P : ∀ i, E i → Y i → ℝ} {U : ∀ i, Y i → E i} {v w z t : ∀ i, E i}
    {S D : ∀ i, Set (X i)}

structure Frame (p : ∀ i, Y i → X i) (P : ∀ i, E i → Y i → ℝ) (U : ∀ i, Y i → E i) : Prop where
  count : Packed p
  expand : ∀ i x, (∑ j, P i x j • U i j) = x

omit [∀ i, Finite (X i)] in
lemma Frame.pull (b : Frame p P U) (k : J → I) :
    Frame (fun j => p (k j)) (fun j => P (k j)) (fun j => U (k j)) :=
  ⟨b.count.pull k,fun j => b.expand (k j)⟩

lemma Frame.test (b : Frame p P U) (a : Local A p (fun i => P i (v i)))
    (e : ∀ i, (A i).Nonempty) {H : ∀ i, E i →L[ℝ] ℝ}
    (g : Local S p (fun i j => H i (U i j))) :
    Tight (fun i => A i ∪ S i) (fun i => H i (v i)) := by
  apply (a.contract g b.count e).by_eq
  intro i
  have h := congrArg (H i) (b.expand i (v i))
  simpa only [map_sum,map_smul,smul_eq_mul] using h.symm

end YMCS.Variation
end
