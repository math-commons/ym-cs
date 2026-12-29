import WilsonSpaceTorusEstimate
/-!
# Cauchy convergence for all spatial windows on the same extracted grids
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

variable (d : BasisData N b k L θ W)
    {f g : Window}


include d

theorem BasisData.fine (p q : ℕ) (f g : Window)
    (w : t ∈ Set.Ioo (0:ℝ) 1) (a : Near (span N) atTop x t) :
    ∃ z, Tendsto (fun i => tested N b k L p q f g i (x i)) atTop (𝓝 z) := by
  let C := fun f g i => tested N b k L p q f g i (x i)
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε e
  have v : 0 < ε/3 := by positivity
  have t₀ : 0 < modulus θ (pad t) + 1 := add_pos (modulus_pos (padding w).1) one_pos
  obtain ⟨r,s,z⟩ := approximate_pair f g t₀ v
  obtain ⟨n,b₁⟩ := Metric.cauchySeq_iff.mp ((d.basic p q r s t w _ a).cauchySeq) _ v
  obtain ⟨m,b₂⟩ := eventually_atTop.mp (d.tests.price p q a w)
  refine ⟨max m n,fun i u j y => ?_⟩
  have d₁ := b₁ i ((le_max_right _ _).trans u) j ((le_max_right _ _).trans y)
  have d₂ := (b₂ i ((le_max_left _ _).trans u) f g _ _).trans_lt z
  have d₃ := (b₂ j ((le_max_left _ _).trans y) f g _ _).trans_lt z
  rw [dist_comm] at d₃
  linarith only [d₁,d₂,d₃,dist_triangle (C f g i) (C (windows r) (windows s) i) (C f g j),
    dist_triangle (C (windows r) (windows s) i) (C (windows r) (windows s) j) (C f g j)]

theorem BasisData.same (p q : ℕ) (f g : Window)
    (w : t ∈ Set.Ioo (0:ℝ) 1) (a : Near (span N) atTop x t) (b₀ : Near (span N) atTop y t)
    {v z : ℂ} (e : Tendsto (fun i => tested N b k L p q f g i (x i)) atTop (𝓝 v))
    (j : Tendsto (fun i => tested N b k L p q f g i (y i)) atTop (𝓝 z)) :
    v = z := by
  by_contra k₀
  have u : 0 < dist v z / 2 := half_pos (dist_pos.mpr k₀)
  have t₀ : 0 < modulus θ (pad t) + 1 := add_pos (modulus_pos (padding w).1) one_pos
  obtain ⟨r,s,l⟩ := approximate_pair f g t₀ u
  have r₁ := le_of_tendsto (e.dist (d.basic p q r s _ w _ a))
    ((d.tests.price p q a w).mono fun _ h => h f g (windows r) (windows s))
  have r₂ := le_of_tendsto (j.dist (d.basic p q r s _ w _ b₀))
    ((d.tests.price p q b₀ w).mono fun _ h => h f g (windows r) (windows s))
  linarith only [l,r₁,r₂,dist_triangle_right v z (W (Nat.pair p r) (Nat.pair q s) t)]

#print axioms BasisData.fine
#print axioms BasisData.same
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
