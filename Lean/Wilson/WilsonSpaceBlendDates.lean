import WilsonSpaceBlendIntegral
/-!
# Independent time rounding through both contacts after spatial tests
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}

variable (h : Palette N b k L F θ) {W : ℕ → ℕ → ℝ → ℂ}

variable (r : Records N b k L F W)
variable {i : ℕ} {s₀ : ℝ}


def twoDates (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ)
    (F : ∀ i, ℕ → Plane.Base (N i) → ℂ) (p q i : ℕ) (v : ℝ × ℝ) :=
  ink N b k L F p q i (gap (span N i) v.1 v.2) - 1

lemma dates_measurable (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ)
    (F : ∀ i, ℕ → Plane.Base (N i) → ℂ) (p q i : ℕ) :
    Measurable (twoDates N b k L F p q i) := by
  unfold twoDates gap
  refine Measurable.sub ?_ measurable_const
  apply (measurable_of_countable (ink N b k L F p q i)).comp
  exact (((measurable_fst.div_const _).mul_const _).floor).add
    (((measurable_snd.div_const _).mul_const _).floor)

include h

theorem Palette.corner (p q : ℕ) :
    ∀ᶠ i in atTop, ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ‖twoDates N b k L F p q i (s,t)‖ ≤ budget θ s := by
  have d : ∀ᶠ i in atTop, ∀ v w, ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ‖plate N b k L p q i (gap (span N i) s t) v w‖ ≤ budget θ s := by
    apply all_positions
    intro v w
    let l := h.pair p q v w
    filter_upwards [(l 0).legal,(l 2).legal,(l 0).prices.cool,(l 2).prices.cool]
      with i f g h₀ l₀
    intro s a t d₀
    obtain ⟨z,e⟩ := gap_range h₀.period a d₀
    exact (norm_sub_le _ _).trans (add_le_add
      (mixed_abs (p:=0) (q:=2) (D:=triple (L i p) (v i) (v i) (atPlace (w i) (L i q)))
        f.1 f.2.1 f.2.2 g.2.2 z e (gap_price h₀ a d₀) (gap_price l₀ a d₀)) norm_one.le)
  filter_upwards [d,h.prices p,h.prices q] with i e f g
  intro s a t m
  rw [twoDates,ink,add_sub_cancel_left]
  exact stencil_unit f g ((norm_nonneg _).trans (e 0 0 s a t m)) (fun v w => e v w s a t m)

include r

theorem Records.tends_dates (p q : ℕ) (a : s ∈ Set.Ioo (0:ℝ) 1) (d : t ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun i => twoDates N b k L F p q i (s,t)) atTop (𝓝 (block W p q (s,t))) := by
  have u := (h.origin 0).prices
  have v : s/2+t/2 ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [a.1,d.1],by linarith [a.2,d.2]⟩
  simp only [block,add_div]
  exact (r p q _ v _ ((u.samples _).plus (u.samples _))).sub_const _

#print axioms dates_measurable
#print axioms Palette.corner
#print axioms Records.tends_dates
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
