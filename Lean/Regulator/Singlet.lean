import WilsonSlice

/-!
# The filled upper spin sector

All upper states and no lower states are occupied. Compression has
weight one even where the upper pivot has a kernel.
-/

namespace YMCS.Singlet
open Matrix WilsonSlice Sector Finset
open scoped ComplexOrder MatrixOrder
noncomputable section

def full (I : Type*) [Fintype I] [DecidableEq I] :
    State (I ⊕ I) (Fintype.card I) :=
  ⟨Finset.univ.image Sum.inl, by rw [card_image_of_injective _ Sum.inl_injective,card_univ]⟩

variable {I : Type*} [Fintype I] [DecidableEq I] (B C V : Mat I)

def upper (I : Type*) [Fintype I] [DecidableEq I] : I ≃ (full I).val :=
  Equiv.ofBijective (fun i => ⟨Sum.inl i,mem_image_of_mem _ (mem_univ i)⟩) (by
    constructor
    · intro i j e
      exact Sum.inl.inj (congrArg Subtype.val e)
    · rintro ⟨x,hx⟩
      obtain ⟨i,_,e⟩ := mem_image.mp hx
      exact ⟨i,Subtype.ext e⟩)

theorem filled (X : Spin I) :
    Fock.lift (Fintype.card I) X (full I) (full I) =
      (X.submatrix Sum.inl Sum.inl).det := by
  rw [Fock.occupied,← det_submatrix_equiv_self (upper I)]
  rfl

theorem invariant (h : V.det = 1) (s : State (I ⊕ I) (Fintype.card I)) :
    Fock.lift (Fintype.card I) (rotation V) s (full I) =
      if s = full I then 1 else 0 := by
  by_cases e : s = full I
  · subst s
    rw [if_pos rfl,filled]
    change (Vᴴ).det = 1
    simp [h]
  rw [if_neg e]
  have ns : ¬s.val ⊆ (full I).val := by
    intro le
    exact e (Subtype.ext (eq_of_subset_of_card_le le (by rw [s.property,(full I).property])))
  obtain ⟨x,ha,hna⟩ := not_subset.mp ns
  obtain ⟨i,hi⟩ := (enumerate s).surjective ⟨x,ha⟩
  have hei : pick s i = x := congrArg Subtype.val hi
  apply det_eq_zero_of_row_eq_zero i
  intro j
  rw [submatrix_apply,hei]
  obtain ⟨y,_,hy⟩ := mem_image.mp (pick_mem (full I) j)
  rw [← hy]
  cases x with
  | inl z => exact (hna (mem_image_of_mem _ (mem_univ z))).elim
  | inr z => rfl

theorem exact_on_regular (h : IsUnit B) :
    SliceWeight.weight (Fintype.card I) (top C) (bottom I) B (full I) (full I) = 1 := by
  rw [SliceWeight.factor _ _ _ _ h,Matrix.smul_apply,smul_eq_mul,filled,transfer]
  change B.det * (B⁻¹).det = 1
  rw [← det_mul,mul_nonsing_inv B (h.map Matrix.detMonoidHom),det_one]

open Filter Topology
theorem compress (h : B.PosSemidef) :
    SliceWeight.weight (Fintype.card I) (top C) (bottom I) B (full I) (full I) = 1 := by
  have e : Continuous (fun D : Mat I =>
      SliceWeight.weight (Fintype.card I) (top C) (bottom I) D (full I) (full I)) :=
    (continuous_apply (full I)).comp ((continuous_apply (full I)).comp
      (SliceWeight.continuous_weight (Fintype.card I) (top C) (bottom I)))
  have a : Continuous (fun s : ℝ => B + s • (1 : Mat I)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have t : Tendsto (fun s : ℝ => B + s • (1 : Mat I)) (𝓝[>] 0) (𝓝 B) := by
    simpa [ContinuousWithinAt] using! a.continuousWithinAt (x := 0) (s := Set.Ioi (0:ℝ))
  apply (isClosed_eq e continuous_const).mem_of_tendsto t
  exact eventually_mem_nhdsWithin.mono fun s hs =>
    exact_on_regular _ C (SliceWeight.loosen _ h hs).isUnit

end
end YMCS.Singlet
