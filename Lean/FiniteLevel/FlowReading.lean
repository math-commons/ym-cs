import FlowSelector
/-!
# A one-size test using a single selected coupling on each refinement
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}

open ThinDisk

def score (k : ℤ) (r n m j i : ℕ) :=
  price r * pureValue k n m j (point (bins n m j) i) + sample k n m j i / 8

lemma score_low (o : 0 < r) (w : ThinDisk.index r ≤ n)
    (u : ¬ ThermalBound.Scalar l r) (m : ℕ) :
    ∀ᶠ j in atTop, ∀ i, eligible l n m j i → score l r n m j i < 1 := by
  filter_upwards [selector o w u m,small o w u m] with j t b i a
  have q := mul_le_mul_of_nonneg_left (b _ (point_mem (bins_pos _ _ _) a.1)) (price_pos r).le
  have c : testPrice r * ceiling r = 1 := mul_inv_cancel₀ (testPrice_pos r).ne'
  have d : price r = testPrice r - 1/4 := by unfold price testPrice; ring
  rw [score]
  have f := t i a
  rw [d] at q ⊢
  linarith only [q,f,c,ceiling_pos r]

lemma score_high (a : 0 < n) (h : ThermalBound.Scalar l r) :
    ∀ᶠ m in atTop, ∀ᶠ j in atTop, ∀ i ≤ bins n m j, 1 < score l r n m j i := by
  filter_upwards [low a h (show (r:ℝ) < price r by unfold price; linarith)] with m v
  filter_upwards [v] with j b i t
  have u := b _ (rel _ (point_mem (bins_pos _ _ _) t))
  have z : 1 < price r * pureValue l n m j (point (bins n m j) i) := by
    rw [pureValue,Real.exp_neg,← div_eq_mul_inv,one_lt_div (exp_pos _)]
    exact u
  exact z.trans_le (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (by norm_num)))

def selected (l r n : ℕ) : Prop :=
  ∃ m, ∃ᶠ j in atTop, ∃ i, eligible l n m j i ∧ 1 ≤ score l r n m j i

theorem selected_iff (o : 0 < r) (w : ThinDisk.index r ≤ n) :
    selected l r n ↔ ThermalBound.Scalar l r := by
  constructor
  · rintro ⟨m,f⟩
    by_contra h
    obtain ⟨_,⟨i,t,v⟩,g⟩ := (f.and_eventually (score_low o w h m)).exists
    exact (g i t).not_ge v
  intro h
  obtain ⟨m,t⟩ := (score_high ((index_pos r).trans_le w) h).exists
  refine ⟨m,Eventually.frequently ?_⟩
  filter_upwards [t] with j z
  obtain ⟨i,u⟩ := exists_eligible l n m j
  exact ⟨i,u,(z _ u.1).le⟩

#print axioms score_low
#print axioms score_high
#print axioms selected_iff

end YMCS.Marked.FiniteLevel.Flow
