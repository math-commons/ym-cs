import WilsonSpaceCompactExcess
/-!
# A uniform error disk for sharp pairs, over all positions and compact interior times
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


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ : Point → E} (r : Represents (shelf R) u.positive u.time φ)

variable [CompleteSpace E]

variable (m : RefinesSpace N)

variable (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    {ψ : Point → D} {g : JointPositive W} {c : ∀ p q, ContinuousOn (W p q) (Set.Ioo 0 1)}
    (z : Represents W g c ψ)

variable {n : ℕ} {a₀ c₀ : Date}


include u r m w z

theorem uniform_sharp (p q : ℕ) {I : Set Date} (h : IsCompact I) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ i in atTop, ∀ s ∈ I, ∀ t ∈ I, ∀ v y : Plane.Base (N i),
      dist (plate N b k L p q i (slotAt (span N) ((s.val+t.val)/2) i) v y)
        (smoothPart u r m w z p q s t (chart _ (v-y))) ≤ missing u r w z p q s t + ε := by
  let F := fun i (x : Date × Date × Plane.Base (N i)) =>
    (x.1,x.2.1,chart (N i) x.2.2)
  let G := fun i (x : Date × Date × Plane.Base (N i)) =>
    sharpExcess u r m w z p q i x.1 x.2.1 x.2.2
  have d : ∀ᶠ i in atTop, ∀ x, F i x ∈ I ×ˢ I ×ˢ (Set.univ : Set Area) → G i x ≤ ε := by
    refine sample_uniform F G (h.prod (h.prod isCompact_univ)) ?_ ?_ e
    · rintro ⟨s,t,v⟩ _
      obtain ⟨x,g⟩ := m v
      exact ⟨fun i => (s,t,x i),tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds g)⟩
    rintro ⟨s,t,v⟩ _ x j
    exact moving_excess u r m w z (v:=fun i => (x i).2.2)
      (a₁:=v) j.snd_nhds.snd_nhds (S:=fun i => (x i).1) (T:=fun i => (x i).2.1)
      (a₀:=s) (c₀:=t) j.fst_nhds j.snd_nhds.fst_nhds p q
  filter_upwards [d] with i b
  intro s g t k₀ v y
  have l := b (s,t,v-y) ⟨g,k₀,Set.mem_univ _⟩
  dsimp only [G,sharpExcess] at l
  have a := (le_max_right _ _).trans l
  simp only [plate,displacement,sub_zero] at a ⊢
  linarith only [a]

#print axioms uniform_sharp
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
