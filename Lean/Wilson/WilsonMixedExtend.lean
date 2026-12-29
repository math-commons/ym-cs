import WilsonMixedUniform
/-!
# Extension from dense samples to all lags, simultaneously in the contour labels
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

variable {θ δ t s : ℝ} {I J : Type*} {f : Filter I} {g : Filter J}
    {S : I → ℕ} {v : I → ℤ → ℝ} {x y : I → ℤ} {φ : J → I}

open Time YMCS.Marked
variable {N₁ : ℕ → Shape} {b : ℕ → ℝ} {C : ∀ i, ℕ → Spatial (N₁ i)}
    {p q : ℕ} {A : Type} [Fintype A] {G : ℝ → ℂ}
    (h : MixedData N₁ b k C θ atTop)


def MixLimit (S : I → ℕ) (v : I → ℤ → ℂ) (f : Filter I) (G : ℝ → ℂ) :=
  ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ x : I → ℤ,
    Near S f x t → Tendsto (fun i => v i (x i)) f (𝓝 (G t))

include h

lemma MixedData.real_lag (r : RationalMixed (span N₁) (mix N₁ b k C p q))
    (v : t ∈ Set.Ioo (0:ℝ) 1) :
    ∃ z : ℂ, Tendsto (fun i => mix N₁ b k C p q i (slotAt (span N₁) t i)) atTop (𝓝 z) := by
  let a := fun s i => mix N₁ b k C p q i (slotAt (span N₁) s i)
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
    (u s b p q _ _ ((h p).prices.samples t) ((h p).prices.samples s))
  obtain ⟨n₁,Q⟩ := Metric.cauchySeq_iff.mp f.cauchySeq _ w
  refine ⟨max n₀ n₁,fun i x j y => ?_⟩
  have e₁ := Q i ((le_max_right _ _).trans x) j ((le_max_right _ _).trans y)
  have e₂ := H i ((le_max_left _ _).trans x)
  have e₃ := H j ((le_max_left _ _).trans y)
  rw [dist_comm] at e₃
  linarith only [e₁,e₂,e₃,
    dist_triangle (a t i) (a s i) (a t j),dist_triangle (a s i) (a s j) (a t j)]

theorem MixedData.extend (r : RationalMixed (span N₁) (mix N₁ b k C p q)) :
    ∃ G, MixLimit (span N₁) (mix N₁ b k C p q) atTop G := by
  have all (t : ℝ) : ∃ z : ℂ, t ∈ Set.Ioo (0:ℝ) 1 →
      Tendsto (fun i => mix N₁ b k C p q i (slotAt (span N₁) t i)) atTop (𝓝 z) := by
    by_cases v : t ∈ Set.Ioo (0:ℝ) 1
    · obtain ⟨z,a⟩ := h.real_lag r v
      exact ⟨z,fun _ => a⟩
    exact ⟨0,fun e => (v e).elim⟩
  choose G g using all
  exact ⟨G,fun t v _ a => h.transfer p q a v (g t v)⟩

#print axioms MixLimit
#print axioms MixedData.real_lag
#print axioms MixedData.extend
end YMCS.Torus.WilsonLoop.Profile
