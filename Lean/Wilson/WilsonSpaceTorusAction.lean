import WilsonSpaceTorusMesh
/-!
# Simultaneous spatial translation invariance and norm continuity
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


include u

theorem TorusLimit.invariant (m : RefinesSpace N) (p q : ℕ) (f g : Window)
    (v : Area) (e : t ∈ Set.Ioo (0:ℝ) 1) :
    R p q (shifted v f) (shifted v g) t = R p q f g t := by
  obtain ⟨z,h⟩ := m v
  have a (f : Window) : Tendsto (fun i => shifted (chart (N i) (z i)) f)
      atTop (𝓝 (shifted v f)) :=
    shifted_continuous.continuousAt.tendsto.comp (h.prodMk_nhds tendsto_const_nhds)
  have r := (u.tests p).prices.samples t
  exact tendsto_nhds_unique ((u.poles p q (a f) (a g) e r).congr fun i => tested_slide _ _ _ _
    _ _ _ _ i _ (z i)) (u.limit p q f g t e _ r)

theorem TorusLimit.lip (p q : ℕ) (e : t ∈ Set.Ioo (0:ℝ) 1) (f g v w : Window) :
    dist (R p q f g t) (R p q v w t) ≤ (dist f v + dist g w) * (modulus θ (pad t) + 1) := by
  have z := (u.tests p).prices.samples t
  exact le_of_tendsto ((u.limit p q f g t e _ z).dist (u.limit p q v w t e _ z))
    ((u.tests.price p q z e).mono fun _ h => h f g v w)

theorem TorusLimit.continuous_tests (p q : ℕ) (e : t ∈ Set.Ioo (0:ℝ) 1) :
    Continuous (fun x : Window × Window => R p q x.1 x.2 t) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have h := (((continuous_fst.dist (continuous_const (y:=x.1))).add
    (continuous_snd.dist (continuous_const (y:=x.2)))).mul
      (continuous_const (y:=modulus θ (pad t)+1))).continuousAt (x:=x)
  change Tendsto _ (𝓝 x) (𝓝 ((dist x.1 x.1 + dist x.2 x.2) * (modulus θ (pad t)+1))) at h
  simp only [dist_self,zero_add,zero_mul] at h
  exact squeeze_zero (fun _ => dist_nonneg) (fun y => u.lip p q e y.1 y.2 x.1 x.2) h

#print axioms TorusLimit.invariant
#print axioms TorusLimit.lip
#print axioms TorusLimit.continuous_tests
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
