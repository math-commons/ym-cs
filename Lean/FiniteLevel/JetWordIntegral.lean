import JetWordSmall
/-!
# Absolute convergence of the lifted product at a fixed cutoff
This bound may depend on the box. Only the estimate of the rooted
logarithm needs to be uniform.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology
namespace YMCS.Curvature.WordBound
open Monomials OrderedExp CountWords AbsoluteSeries OwnerLimit

variable {ι α E : Type} [LinearOrder ι] [MeasurableSpace E] [Countable ι] [Countable α]
  (D : Data ι α E ℂ) {b : ℝ} (d : ℕ) (hb : 1 ≤ b)

def letter (B : Finset ι) (i : ι) (X : ι → E) (w : Word α) :=
  if D.lists.S (i,w) ⊆ B then (book D d hb).φ (i,w) X else 0

def column (B : Finset ι) (i : ι) (X : ι → E) :=
  1 + ∑' w, letter D d hb B i X w

lemma envelope (B : Finset ι) (i : ι) (X : ι → E) (w : Word α) :
    ‖letter D d hb B i X w‖ ≤ b^d * value D.form.b w := by
  let h := assign D.form B
  have hn := zero_le_one.trans hb
  have v := dominated (h.dom i X) w
  rw [← h.kept] at v
  have f : ‖letter D d hb B i X w‖ =
      weight D.degree b d w * ‖if D.lists.S (i,w) ⊆ B then D.lists.φ (i,w) X else 0‖ := by
    unfold letter
    split
    · have h0 : 0 ≤ weight D.degree b d w := pow_nonneg hn _
      simp only [book,norm_smul,norm_mul,norm_atom,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg h0,norm_one,mul_one]
    · simp
  rw [f]
  exact mul_le_mul (pow_le_pow_right₀ hb (min_le_left _ _)) v (norm_nonneg _) (pow_nonneg hn _)

theorem converges (B : Finset ι) (i : ι) (X : ι → E) :
    Summable (letter D d hb B i X) :=
  ((majorant D.form.nn D.form.abs.hasSum).summable.mul_left (b^d)).of_norm_bounded
    (envelope D d hb B i X)

lemma cut (B : Finset ι) (L : Finset (ι × Word α)) (i : ι) (X : ι → E) :
    pieces (book D d hb) B L i X = 1 + ∑ k ∈ L, atOwner i (letter D d hb B i X) k := by
  unfold pieces OwnerProduct.coord keep
  rw [sum_filter,sum_filter]
  congr 1
  refine sum_congr rfl ?_
  rintro ⟨j,w⟩ _
  by_cases h : j = i
  · subst j
    simp [atOwner,letter,book,Data.lists]
  · simp [atOwner,book,Data.lists,h]

theorem expansion [DecidableEq α] (B : Finset ι) :
    Expansion (book D d hb) B (column D d hb B) := by
  constructor
  · refine ⟨1 + b^d*(NormedSpace.exp (∑' a, D.form.b a)-1),?_⟩
    intro L i X
    rw [cut]
    have hs := OrderedExp.single i ((majorant D.form.nn D.form.abs.hasSum).mul_left (b^d))
    have dom : ∀ k, ‖atOwner i (letter D d hb B i X) k‖ ≤
        atOwner i (fun w => b^d*value D.form.b w) k := by
      intro k
      unfold atOwner
      split
      · exact envelope D d hb B i X _
      · simp
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,← hs.tsum_eq]
    exact add_le_add le_rfl ((norm_sum_le _ _).trans ((sum_le_sum (fun k _ => dom k)).trans
      (hs.summable.sum_le_tsum _ (fun k _ => (norm_nonneg _).trans (dom k)))))
  · intro i _ X
    simp_rw [cut]
    have h := OrderedExp.single i (converges D d hb B i X).hasSum
    exact tendsto_const_nhds.add h

end YMCS.Curvature.WordBound
end
