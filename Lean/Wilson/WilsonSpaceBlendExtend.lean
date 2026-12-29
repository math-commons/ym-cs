import WilsonSpaceBlendPick
/-!
# Simultaneous approximation of every interior time after spatial smearing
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

variable (h : Palette N b k L F θ) (p q : ℕ)


include h


theorem Palette.transfer (a : Near (span N) atTop x t) (u : t ∈ Set.Ioo (0:ℝ) 1)
    {z : ℂ} (r : Tendsto (fun i => ink N b k L F p q i (slotAt (span N) t i)) atTop (𝓝 z)) :
    Tendsto (fun i => ink N b k L F p q i (x i)) atTop (𝓝 z) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  have d : 0 < ε/2 := by positivity
  obtain ⟨δ,v,g⟩ := h.close u d
  filter_upwards [g t (by simpa using v) p q _ _ a ((h.origin p).prices.samples t),
    Metric.tendsto_nhds.mp r _ d] with i b₀ c
  exact lt_of_le_of_lt (dist_triangle _ _ _)
    ((add_lt_add b₀ c).trans_eq (add_halves _))



lemma Palette.real_lag {p q : ℕ} (r : RationalMixed (span N) (ink N b k L F p q))
    (v : t ∈ Set.Ioo (0:ℝ) 1) :
    ∃ z : ℂ, Tendsto (fun i => ink N b k L F p q i (slotAt (span N) t i)) atTop (𝓝 z) := by
  let a := fun s i => ink N b k L F p q i (slotAt (span N) s i)
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε e
  have w : 0 < ε/3 := by positivity
  obtain ⟨δ,d,u⟩ := h.close v w
  obtain ⟨s,l,y⟩ := exists_rat_btwn (lt_min v.2 (lt_add_of_pos_right _ d))
  obtain ⟨c,j⟩ := lt_min_iff.mp y
  obtain ⟨z,f⟩ := r s ⟨v.1.trans l,c⟩
  have b : |(s:ℝ)-t| < δ := by
    rw [abs_of_pos (sub_pos.mpr l)]
    exact sub_lt_iff_lt_add'.mpr j
  obtain ⟨n₀,H⟩ := eventually_atTop.mp
    (u s b p q _ _ ((h.origin p).prices.samples t) ((h.origin p).prices.samples s))
  obtain ⟨n₁,Q⟩ := Metric.cauchySeq_iff.mp f.cauchySeq _ w
  refine ⟨max n₀ n₁,fun i x j y => ?_⟩
  have e₁ := Q i ((le_max_right _ _).trans x) j ((le_max_right _ _).trans y)
  have e₂ := H i ((le_max_left _ _).trans x)
  have e₃ := H j ((le_max_left _ _).trans y)
  rw [dist_comm] at e₃
  linarith only [e₁,e₂,e₃,
    dist_triangle (a t i) (a s i) (a t j),dist_triangle (a s i) (a s j) (a t j)]

theorem Palette.extend {p q : ℕ} (r : RationalMixed (span N) (ink N b k L F p q)) :
    ∃ G, MixLimit (span N) (ink N b k L F p q) atTop G := by
  have all (t : ℝ) : ∃ z : ℂ, t ∈ Set.Ioo (0:ℝ) 1 →
      Tendsto (fun i => ink N b k L F p q i (slotAt (span N) t i)) atTop (𝓝 z) := by
    by_cases v : t ∈ Set.Ioo (0:ℝ) 1
    · obtain ⟨z,a⟩ := h.real_lag r v
      exact ⟨z,fun _ => a⟩
    exact ⟨0,fun e => (v e).elim⟩
  choose G g using all
  exact ⟨G,fun t v _ a => h.transfer p q a v (g t v)⟩


#print axioms Palette.transfer
#print axioms Palette.real_lag
#print axioms Palette.extend
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
