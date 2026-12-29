import WilsonSpacePacketGap
/-!
# Lattice kernels on a fixed pair of unit intervals
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked

open scoped ENNReal
variable {s t θ : ℝ} {p q S : ℕ} {v : ℤ → ℝ}

open Time
variable {N : ℕ → Shape} {b : ℕ → ℝ} {C : ∀ i, ℕ → Spatial (N i)}
    {k : ℕ} {W : ℕ → ℕ → ℝ → ℂ} (r : MatrixLimit N b k C θ W)


def budget (θ s : ℝ) := 2^θ * envelope θ s + 1

def slots (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ)
    (C : ∀ i, ℕ → Spatial (N i)) (p q i : ℕ) (x : ℝ × ℝ) :=
  mix N b k C p q i (gap (span N i) x.1 x.2) - 1

def block (W : ℕ → ℕ → ℝ → ℂ) (p q : ℕ) (x : ℝ × ℝ) :=
  W p q ((x.1 + x.2)/2) - 1

lemma int_budget (lt : θ < 1) : Integrable (budget θ) clock := by
  have h : Integrable (envelope θ) clock := integrable_envelope lt
  exact (h.const_mul _).add (integrable_const _)

lemma slots_measurable (N : ℕ → Shape) (b : ℕ → ℝ) (k : ℕ)
    (C : ∀ i, ℕ → Spatial (N i)) (p q i : ℕ) : Measurable (slots N b k C p q i) := by
  unfold slots gap
  refine Measurable.sub ?_ measurable_const
  apply (measurable_of_countable (mix N b k C p q i)).comp
  exact (((measurable_fst.div_const _).mul_const _).floor).add
    (((measurable_snd.div_const _).mul_const _).floor)

include r

theorem slots_budget (p q : ℕ) :
    ∀ᶠ i in atTop, ∀ s ∈ Set.Ioo (0:ℝ) 1, ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ‖slots N b k C p q i (s,t)‖ ≤ budget θ s := by
  filter_upwards [(r.data p).legal,(r.data q).legal,
    (r.data p).prices.cool,(r.data q).prices.cool] with i f g h l
  intro s a t d
  obtain ⟨z,e⟩ := gap_range h.period a d
  unfold slots budget
  exact (norm_sub_le _ _).trans (add_le_add
    (mixed_abs f.1 f.2.1 f.2.2 g.2.2 z e (gap_price h a d) (gap_price l a d))
    (le_of_eq (norm_one)))

theorem tends_slots (p q : ℕ) (a : s ∈ Set.Ioo (0:ℝ) 1) (d : t ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun i => slots N b k C p q i (s,t)) atTop (𝓝 (block W p q (s,t))) := by
  have u := (r.data p).prices
  have v : s/2+t/2 ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [a.1,d.1],by linarith [a.2,d.2]⟩
  simp only [block,add_div]
  exact (r.samples p q _ v _ ((u.samples _).plus (u.samples _))).sub_const _

#print axioms int_budget
#print axioms slots_measurable
#print axioms slots_budget
#print axioms tends_slots
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
