import WOffsetPower
/-! Use the uncut contact estimate with both spatial arguments free. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ : ℝ} {u : ℕ → ℤ}
    {v : ∀ i, Plane.Base (M i)}

variable {L : ℕ → ℕ → ℕ} {p q : ℕ} {C : Date × Area → ℂ} {ρ : ℝ} {z : Area}
    (d : Setting M b₀ k (fun i => L i p) (fun i => L i q) θ α γ)
    (g : Response M b₀ k L p q α γ C)

def sampleTime (M : ℕ → Shape) (b₀ : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ)
    (p q i : ℕ) (x y : Plane.Base (M i)) (t : ℝ) :=
  plate M b₀ k L p q i (slotAt (span M) t i) x y

def interior (C : Date × Area → ℂ) (z : Area) (t : ℝ) :=
  if h : t ∈ Set.Ioo (0:ℝ) 1 then C (⟨t,h⟩,z) else 0

lemma interior_measurable (c : Continuous C) (z : Area) :
    AEStronglyMeasurable (interior C z) (volume.restrict (Set.Ioo (0:ℝ) 1)) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
  apply continuousOn_iff_continuous_restrict.mpr
  have h : (Set.Ioo (0:ℝ) 1).restrict (interior C z) = fun t => C (t,z) := by
    funext t;exact dif_pos t.property
  rw [h]
  exact c.comp (continuous_id.prodMk continuous_const)

lemma all_dominate (h : Aperture M b₀ k L θ) (p q : ℕ) :
    ∀ᶠ i in atTop, ∀ v y : Plane.Base (M i), ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ‖sampleTime M b₀ k L p q i v y t‖ ≤ envelope θ t + 1 := by
  have a : Palette M b₀ k L (fun _ _ _ => 0) θ := ⟨h,fun _ => by simp⟩
  apply all_positions
  intro v y
  filter_upwards [(a.pair p q v y).dominate 0 2] with i e
  exact fun _ t => (norm_sub_le _ _).trans (add_le_add (e _ t) norm_one.le)

lemma gap_eventual {x : UnitAddCircle} {v : ℕ → UnitAddCircle} (a : 0 ≤ γ)
    (b : Gap α γ x) (l : Tendsto v atTop (𝓝 x)) :
    ∀ᶠ i in atTop, Gap α γ (v i) :=
  ((fraction_at a b).tendsto.comp l).eventually (isOpen_Ioo.mem_nhds b)

include d g in
theorem limit_dominate (h : Aperture M b₀ k L θ) (m : RefinesSpace M)
    (b : Separated α γ z) (t : Date) : ‖C (t,z)‖ ≤ envelope θ t.val + 1 := by
  obtain ⟨x,e⟩ := m z
  have y := g.sharp t _ (d.A.prices.samples t.val) z b x (fun _ => 0)
    (by simpa only [sub_zero] using e)
  exact le_of_tendsto y.norm ((all_dominate h p q).mono fun i a => a _ _ t.val t.property)

#print axioms limit_dominate
#print axioms interior_measurable

end YMCS.Torus.WilsonLoop.Time.Separation
