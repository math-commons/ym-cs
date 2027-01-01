import FrequencyTiles
/-!
# Every fixed point eventually lies in a unique shrinking frequency cell
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
variable {D N n i j : ℕ}

def side (a : Pair) := a.1 * a.2

lemma first : Tendsto (fun a : Pair => a.1) atTop atTop :=
  tendsto_atTop.2 (fun k => (eventually_ge_atTop (k,0)).mono (fun _ h => h.1))
lemma second : Tendsto (fun a : Pair => a.2) atTop atTop :=
  tendsto_atTop.2 (fun k => (eventually_ge_atTop (0,k)).mono (fun _ h => h.2))

lemma firstR : Tendsto (fun a : Pair => (a.1:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp first
lemma secondR : Tendsto (fun a : Pair => (a.2:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp second
lemma both : ∀ᶠ a : Pair in atTop, 2 ≤ a.1 ∧ 2 ≤ a.2 := eventually_ge_atTop (2,2)

lemma locate (x : ℝ) :
    ∀ᶠ a : Pair in atTop, ∃ i < side a, index (side a) i = ⌊x * a.1⌋ := by
  filter_upwards [both,secondR.eventually (eventually_gt_atTop (2*|x|+2))] with a h u
  have p : 0 < (a.1:ℝ) := by exact_mod_cast (show 0 < a.1 by omega)
  have q : 2 ≤ (a.1:ℝ) := by exact_mod_cast h.1
  have l := mul_lt_mul_of_pos_right u p
  have v := mul_le_mul_of_nonneg_right (le_abs_self x) p.le
  have w := mul_le_mul_of_nonneg_right (neg_le_abs x) p.le
  apply index_range
  · have b : -((side a:ℕ):ℝ) ≤ 2*(⌊x * a.1⌋:ℝ) := by
      rw [side,Nat.cast_mul]
      linarith [Int.lt_floor_add_one (x*a.1)]
    exact_mod_cast b
  have b : 2*(⌊x * a.1⌋:ℝ) < ((side a:ℕ):ℝ) := by
    rw [side,Nat.cast_mul]
    linarith [Int.floor_le (x*a.1)]
  exact_mod_cast b

lemma cover (x : Plane) :
    ∀ᶠ a : Pair in atTop, ∃ k ∈ box (side a), x ∈ tile a.1 (side a) k := by
  filter_upwards [both,locate (x 0),locate (x 1)] with a h u v
  have p : 0 < (a.1:ℝ) := by exact_mod_cast (show 0 < a.1 by omega)
  obtain ⟨i,hi,e⟩ := u
  obtain ⟨j,hj,f⟩ := v
  refine ⟨(i,j),by simp [box,hi,hj],?_⟩
  intro l _
  have r (y : ℝ) : y ∈ Set.Ico ((⌊y*a.1⌋:ℝ)/a.1) ((⌊y*a.1⌋:ℝ)/a.1+1/a.1) := by
    rw [Set.mem_Ico,← add_div,div_le_iff₀ p,lt_div_iff₀ p]
    exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  have t : l=0 ∨ l=1 := by fin_cases l <;> decide
  rcases t with rfl|rfl
  · simpa only [corner,Matrix.cons_val_zero,e] using r (x 0)
  · simpa only [corner,Matrix.cons_val_one,f] using! r (x 1)

def cell (x : Plane) (a : Pair) : Pair :=
  if h : ∃ k ∈ box (side a), x ∈ tile a.1 (side a) k then h.choose else (0,0)

lemma selected (x : Plane) : ∀ᶠ a : Pair in atTop,
    cell x a ∈ box (side a) ∧ x ∈ tile a.1 (side a) (cell x a) := by
  filter_upwards [cover x] with a h
  rw [cell,dif_pos h]
  exact h.choose_spec

lemma shrink (x : Plane) (l : Fin 2) :
    Tendsto (fun a => corner a.1 (side a) (cell x a) l) atTop (𝓝 (x l)) := by
  have r := (tendsto_inv_atTop_zero.comp firstR).const_sub (x l)
  rw [sub_zero] at r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' r tendsto_const_nhds
  · filter_upwards [selected x] with a h
    have v := (h.2 l (Set.mem_univ _)).2
    simp only [Function.comp_apply,← one_div]
    linarith
  filter_upwards [selected x] with a h using (h.2 l (Set.mem_univ _)).1

#print axioms shrink

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
end
