import FoldFrequencies
/-!
# A piecewise constant function with exactly the finite-sum integral
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
variable {D N n i j : ℕ}

abbrev Plane := Fin 2 → ℝ
abbrev Pair := ℕ × ℕ
def corner (D N : ℕ) (k : Pair) : Plane :=
  ![(index N k.1 : ℝ)/D,(index N k.2 : ℝ)/D]
def tile (D N : ℕ) (k : Pair) : Set Plane :=
  Set.univ.pi (fun i => Set.Ico (corner D N k i) (corner D N k i + 1/D))
def step (D N : ℕ) (f : Pair → ℝ) (x : Plane) :=
  ∑ k ∈ box N, (tile D N k).indicator (fun _ => f k) x

lemma tile_meas (D N : ℕ) (k : Pair) : MeasurableSet (tile D N k) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

lemma tile_area (D N : ℕ) (k : Pair) :
    MeasureTheory.volume (tile D N k) = ENNReal.ofReal (1/(D:ℝ)^2) := by
  rw [tile,volume_pi_pi,Fin.prod_univ_two]
  simp only [Real.volume_Ico,add_sub_cancel_left,← sq,← ENNReal.ofReal_pow (by positivity : 0 ≤ 1/(D:ℝ)),
    div_pow,one_pow]

lemma step_meas (D N : ℕ) (f : Pair → ℝ) : Measurable (step D N f) :=
  Finset.measurable_sum _ (fun k _ => measurable_const.indicator (tile_meas D N k))

theorem step_integral (D N : ℕ) (f : Pair → ℝ) :
    (∫ x, step D N f x) = (∑ k ∈ box N, f k) / (D:ℝ)^2 := by
  unfold step
  rw [integral_finsetSum]
  · simp only [integral_indicator (tile_meas _ _ _),setIntegral_const,Measure.real,tile_area,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 1/(D:ℝ)^2),smul_eq_mul,← mul_sum]
    ring
  intro k _
  apply IntegrableOn.integrable_indicator _ (tile_meas D N k)
  exact integrableOn_const (by rw [tile_area]; exact ENNReal.ofReal_lt_top.ne)

lemma in_tile {k : Pair} {x : Plane} (d : 0 < D) (h : x ∈ tile D N k) (i : Fin 2) :
    corner D N k i * D = (⌊x i * D⌋ : ℝ) := by
  have v := h i (Set.mem_univ _)
  have p : 0 < (D:ℝ) := by positivity
  have u := mul_le_mul_of_nonneg_right v.1 p.le
  have w := mul_lt_mul_of_pos_right v.2 p
  rw [add_mul,div_mul_cancel₀ _ p.ne'] at w
  have t : i=0 ∨ i=1 := by fin_cases i <;> decide
  rcases t with rfl|rfl <;> simp only [corner,Matrix.cons_val_zero,Matrix.cons_val_one,
    div_mul_cancel₀ _ p.ne'] at u w ⊢
  · rw [Int.floor_eq_iff.mpr ⟨u,w⟩]
  · rw [Int.floor_eq_iff.mpr ⟨u,w⟩]

lemma unique_tile {x : Plane} {k l : Pair} (d : 0 < D)
    (hk : k ∈ box N) (hl : l ∈ box N) (a : x ∈ tile D N k) (b : x ∈ tile D N l) :
    k = l := by
  simp only [box,mem_product,mem_range] at hk hl
  have h (i) := (in_tile d a i).trans (in_tile d b i).symm
  have u := h 0
  have v := h 1
  simp only [corner,Matrix.cons_val_zero,Matrix.cons_val_one,
    div_mul_cancel₀ _ (by positivity : (D:ℝ) ≠ 0)] at u v
  exact Prod.ext (index_inj hk.1 hl.1 (by exact_mod_cast u)) (index_inj hk.2 hl.2 (by exact_mod_cast v))

lemma step_eq {x : Plane} {k : Pair} (d : 0 < D) (f : Pair → ℝ)
    (hk : k ∈ box N) (a : x ∈ tile D N k) : step D N f x = f k := by
  rw [step,sum_eq_single_of_mem k hk,Set.indicator_of_mem a]
  exact fun l hl h => Set.indicator_of_notMem (fun b => h (unique_tile d hl hk b a)) _

#print axioms step_integral
#print axioms step_eq

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
end
