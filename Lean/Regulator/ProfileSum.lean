import SpatialProfile
/-! Sum over an internal location with no volume factor. The arbitrary
index change in Local includes simultaneous testing at *all* locations. -/
set_option autoImplicit false
open Filter Topology Finset Metric Real
open scoped Classical ContDiff
noncomputable section
namespace YMCS.Variation
variable {I J : Type} {X : I → Type} [∀ i, PseudoMetricSpace (X i)]
    {A B C : ∀ i, Set (X i)} {f g h : I → ℝ} {r s K L : ℝ}
variable {Y : I → Type} {p : ∀ i, Y i → X i} {F G : ∀ i, Y i → ℝ}

def Local (A : ∀ i, Set (X i)) (p : ∀ i, Y i → X i) (F : ∀ i, Y i → ℝ) : Prop :=
  ∀ (J : Type) (v : J → I) (u : ∀ j, Y (v j)),
    Tight (fun j => insert (p (v j) (u j)) (A (v j))) (fun j => F (v j) (u j))

lemma Local.pull (a : Local A p F) (v : J → I) :
    Local (fun j => A (v j)) (fun j => p (v j)) (fun j => F (v j)) :=
  fun _ w u => a _ (v ∘ w) u

lemma Local.add (a : Local A p F) (b : Local A p G) :
    Local A p (fun i => F i + G i) :=
  fun _ v u => (a _ v u).add (b _ v u)

lemma Local.sub (a : Local A p F) (b : Local A p G) :
    Local A p (fun i => F i - G i) :=
  fun _ v u => (a _ v u).sub (b _ v u)

lemma Local.uniform (a : Local A p F) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
    ∀ i y, |F i y| ≤ K * exp (-r * diam (insert (p i y) (A i))) := by
  obtain ⟨r,K,d,k,u⟩ := a _ (fun t : Sigma Y => t.1) (fun t => t.2)
  exact ⟨r,K,d,k,fun i y => u ⟨i,y⟩⟩

variable [∀ i, Fintype (Y i)]

def Packed (p : ∀ i, Y i → X i) :=
  ∀ s : ℝ, 0 < s → ∃ L : ℝ, 0 ≤ L ∧ ∀ i (x : X i), ∑ y, exp (-s * dist x (p i y)) ≤ L

lemma Packed.pull (a : Packed p) (v : J → I) :
    Packed (fun j => p (v j)) := by
  intro s d
  obtain ⟨L,h,b⟩ := a s d
  exact ⟨L,h,fun j => b (v j)⟩

variable [∀ i, Finite (X i)]

theorem Local.sum (a : Local A p F) (b : Packed p) (e : ∀ i, (A i).Nonempty) :
    Tight A (fun i => ∑ y, F i y) := by
  obtain ⟨r,K,d,k,u⟩ := a.uniform
  obtain ⟨L,l,m⟩ := b (r/2) (half_pos d)
  refine ⟨r/2,K*L,half_pos d,by positivity,fun i => ?_⟩
  obtain ⟨x,hx⟩ := e i
  rw [mul_right_comm]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (m i x) (by positivity)))
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  refine (u i y).trans ?_
  rw [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ k
  apply exp_le_exp.mpr
  let S := insert (p i y) (A i)
  have s : diam (A i) ≤ diam S :=
    diam_mono (Set.subset_insert _ _) (Set.toFinite _).isBounded
  have t : dist x (p i y) ≤ diam S :=
    dist_le_diam_of_mem (Set.toFinite _).isBounded (Or.inr hx) (Or.inl rfl)
  change -r * diam S ≤ _
  nlinarith

omit [∀ i, Fintype (Y i)] in
lemma Local.join (a : Local A p F) (b : Local B p G) :
    Local (fun i => A i ∪ B i) p (fun i y => F i y * G i y) := by
  intro J v u
  refine (a _ v u).merge (b _ v u) (fun j => ⟨_,Or.inl rfl,Or.inl rfl⟩) ?_
  intro j
  exact fun _ h => by
    rcases h with h | (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

theorem Local.contract (a : Local A p F) (b : Local B p G)
    (d : Packed p) (e : ∀ i, (A i).Nonempty) :
    Tight (fun i => A i ∪ B i) (fun i => ∑ y, F i y * G i y) :=
  (a.join b).sum d (fun i => (e i).mono Set.subset_union_left)

omit [∀ i, Finite (X i)] in
lemma Packed.via {Z : I → Type} [∀ i, Fintype (Z i)] (a : Packed p)
    (w : ∀ i, Z i → Y i) (h : ∀ i, Function.Injective (w i)) :
    Packed (fun i z => p i (w i z)) := by
  intro s d
  obtain ⟨L,k,b⟩ := a s d
  refine ⟨L,k,fun i x => le_trans ?_ (b i x)⟩
  let f := fun y => exp (-s * dist x (p i y))
  have t := sum_image (f := f) (s := univ) (h i).injOn
  refine le_trans t.ge ?_
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)

omit [∀ i, Finite (X i)] in
lemma Packed.both {Z : I → Type} [∀ i, Fintype (Z i)] {q : ∀ i, Z i → X i}
    (a : Packed p) (b : Packed q) :
    Packed (fun i => Sum.elim (p i) (q i)) := by
  intro s d
  obtain ⟨L,k,c⟩ := a s d
  obtain ⟨K,h,g⟩ := b s d
  refine ⟨L+K,by positivity,fun i x => ?_⟩
  rw [Fintype.sum_sum_type]
  exact add_le_add (c i x) (g i x)

end YMCS.Variation
end
