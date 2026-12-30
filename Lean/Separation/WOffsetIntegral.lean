import WOffsetEndpoint
/-! Strong convergence with the time endpoints included in the integration. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k : ℕ}

open Profile.Quadrature.Reconstruction
open scoped InnerProductSpace
variable {M : ℕ → Shape} {b₀ : ℕ → ℝ} {θ α γ : ℝ} {u : ℕ → ℤ}
    {v : ∀ i, Plane.Base (M i)}

variable {L : ℕ → ℕ → ℕ} {p q : ℕ} {C : Date × Area → ℂ} {ρ : ℝ} {z : Area}
    (d : Setting M b₀ k (fun i => L i p) (fun i => L i q) θ α γ)
    (g : Response M b₀ k L p q α γ C)

def cost (M : ℕ → Shape) (b₀ : ℕ → ℝ) (k : ℕ) (L : ℕ → ℕ → ℕ)
    (p q : ℕ) (C : Date × Area → ℂ) (ρ : ℝ) (i : ℕ) (v y : Plane.Base (M i)) (t : ℝ) :=
  ‖sampleTime M b₀ k L p q i v y t - interior C (chart _ (v-y)) t‖ ^ ρ

variable (h : Aperture M b₀ k L θ) (m : RefinesSpace M) (r : 0 < ρ)

include g r in
lemma cost_measurable (i : ℕ) (v y : Plane.Base (M i)) :
    AEStronglyMeasurable (cost M b₀ k L p q C ρ i v y) (volume.restrict (Set.Ioo (0:ℝ) 1)) := by
  have a : Measurable (sampleTime M b₀ k L p q i v y) :=
    measurable_mixedStep _ (fun u => plate M b₀ k L p q i u v y)
  have b : Continuous (fun x : ℝ => x ^ ρ) :=
    continuous_id.rpow_const (fun _ => Or.inr r.le)
  exact b.comp_aestronglyMeasurable
    (a.aestronglyMeasurable.sub (interior_measurable g.joint _)).norm

include d g h m r

theorem cost_major :
    ∀ᶠ i in atTop, ∀ v y : Plane.Base (M i), Separated α γ (chart _ (v-y)) →
      ∀ᵐ t ∂volume.restrict (Set.Ioo (0:ℝ) 1),
        ‖cost M b₀ k L p q C ρ i v y t‖ ≤ roof θ ρ t := by
  filter_upwards [all_dominate h p q,d.A.prices.cool] with i u e
  intro v y b
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t a
  rw [cost,interior,dif_pos a,Real.norm_of_nonneg (by positivity)]
  exact roof_major e.power.le r a (u v y t a) (limit_dominate d g h m b ⟨t,a⟩)

theorem moving_integral (w : θ*ρ < 1) (b : Separated α γ z)
    {y : ∀ i, Plane.Base (M i)}
    (e : Tendsto (fun i => chart (M i) (v i-y i)) atTop (𝓝 z)) :
    Tendsto (fun i => ∫ t in Set.Ioo (0:ℝ) 1,
      cost M b₀ k L p q C ρ i (v i) (y i) t) atTop (𝓝 0) := by
  conv_rhs => rw [← integral_zero (μ:=volume.restrict (Set.Ioo (0:ℝ) 1)) (G:=ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence (l:=atTop)
    (F:=fun i => cost M b₀ k L p q C ρ i (v i) (y i)) (f:=fun _ => 0) (roof θ ρ)
    (Eventually.of_forall (fun i => cost_measurable g r i _ _)) ?_ (roof_integrable w) ?_
  · filter_upwards [cost_major d g h m r,gap_eventual d.b.1 b.1 e.fst_nhds,
      gap_eventual d.b.1 b.2 e.snd_nhds] with i x a c
    exact x _ _ ⟨a,c⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t a
  let T : Date := ⟨t,a⟩
  have x := g.sharp T _ (d.A.prices.samples t) z b v y e
  have s := g.joint.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=T)).prodMk_nhds e)
  have u := (x.sub s).norm.rpow_const (p:=ρ) (Or.inr r.le)
  rw [sub_self,norm_zero,Real.zero_rpow r.ne'] at u
  simpa only [cost,interior,dif_pos a] using! u

#print axioms moving_integral
#print axioms cost_major

end YMCS.Torus.WilsonLoop.Time.Separation
