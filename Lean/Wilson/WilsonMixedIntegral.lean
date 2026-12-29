import WilsonMixedWall
/-!
# Integrability and contact convergence of the actual complex mixed two-point functions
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

variable {θ δ t s : ℝ} {I J : Type} {f : Filter I} {g : Filter J}
    {S : I → ℕ} {v : I → ℤ → ℝ} {x y : I → ℤ} {φ : J → I}

open Time YMCS.Marked
variable {N₁ : I → Shape} {b : I → ℝ} {C : ∀ i, ℕ → Spatial (N₁ i)}
    {p q : ℕ} {A : Type} [Fintype A] {G : ℝ → ℂ}

variable (h : MixedData N₁ b k C θ f) {W : ℕ → ℕ → ℝ → ℂ} [NeBot f]

variable (r : AllMixed N₁ b k C f W)


def mixedStep (S : ℕ) (v : ℤ → ℂ) (t : ℝ) := v ⌊t*S⌋

lemma measurable_mixedStep (S : ℕ) (v : ℤ → ℂ) : Measurable (mixedStep S v) :=
  (measurable_of_countable v).comp (measurable_id.mul_const (S:ℝ)).floor

include h

omit [NeBot f] in
lemma MixedData.dominate (p q : ℕ) :
    ∀ᶠ i in f, ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ‖mixedStep (span N₁ i) (mix N₁ b k C p q i) t‖ ≤ envelope θ t := by
  filter_upwards [(h p).legal,(h q).legal,(h p).prices.cool,(h q).prices.cool]
    with i α β c w
  intro t u
  obtain ⟨z,d⟩ := floor_fits c.period u
  exact mixed_abs α.1 α.2.1 α.2.2 β.2.2 z d ((le_abs_self _).trans (c.dominate u))
    ((le_abs_self _).trans (w.dominate u))

include r

theorem AllMixed.dominate (p q : ℕ) (u : t ∈ Set.Ioo (0:ℝ) 1) :
    ‖W p q t‖ ≤ envelope θ t :=
  le_of_tendsto (r p q t u _ ((h p).prices.samples t)).norm
    ((h.dominate p q).mono (fun _ v => v _ u))

theorem AllMixed.integrable (p q : ℕ) (lt : θ < 1) :
    IntegrableOn (W p q) (Set.Ioo 0 1) := by
  apply (integrable_envelope lt).mono' ((r.continuous h p q).aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t u
  exact r.dominate h p q u

theorem AllMixed.strong [f.IsCountablyGenerated] (p q : ℕ) (lt : θ < 1) :
    Tendsto (fun i => ∫ t in Set.Ioo (0:ℝ) 1,
        ‖mixedStep (span N₁ i) (mix N₁ b k C p q i) t - W p q t‖) f (𝓝 0) := by
  have m := (r.continuous h p q).aestronglyMeasurable (μ:=volume) measurableSet_Ioo
  have d := integrable_envelope lt
  conv_rhs => rw [← integral_zero (μ:=volume.restrict (Set.Ioo (0:ℝ) 1)) (G:=ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence (l:=f)
    (F:=fun i t => ‖mixedStep (span N₁ i) (mix N₁ b k C p q i) t - W p q t‖)
    (f:=fun _ => (0:ℝ)) (fun t => envelope θ t + envelope θ t)
    (Eventually.of_forall (fun i => ?_)) ?_ (d.add d) ?_
  · exact ((measurable_mixedStep _ _).aestronglyMeasurable.sub m).norm
  · filter_upwards [h.dominate p q] with i c
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t u
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (c t u) (r.dominate h p q u))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t u
  have z := ((r p q _ u _ ((h p).prices.samples t)).sub_const (W p q t)).norm
  rw [sub_self,norm_zero] at z
  exact z

#print axioms MixedData.dominate
#print axioms AllMixed.dominate
#print axioms AllMixed.integrable
#print axioms AllMixed.strong
end YMCS.Torus.WilsonLoop.Profile
