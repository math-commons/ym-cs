import JointSmall
import MobileRecovery

/-!
# Joint convergence of the genuine signed output at a moving final coupling
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}


def Inside (V : ℝ) (M : Shape) (F : ℝ) :=
  ∃ a, 0 < a ∧ ObservationWindow a V M ∈ 𝓝 F

lemma output_point (g : ObservedTheory l τ k V) (w : Inside V M F) (U : Field M) :
    Tendsto (fun u : ℝ × ℕ => observedValue l τ k u.2 M u.1 U) (band F)
      (𝓝 (limitValue l τ k M F U)) := by
  obtain ⟨a,p,m⟩ := w
  obtain ⟨_,s,c,_⟩ := g a p M
  have d : Tendsto Prod.fst (band F) (𝓝 F) := tendsto_fst
  have t : Tendsto Prod.snd (band F) atTop := tendsto_snd
  have e : Tendsto (fun u : ℝ × ℕ => (u.1,U)) (band F) (𝓝[ObservationDomain a V M] (F,U)) :=
    tendsto_nhdsWithin_iff.mpr ⟨d.prodMk_nhds tendsto_const_nhds,d.eventually m⟩
  have f : F ∈ ObservationWindow a V M := mem_of_mem_nhds m
  have y := (c (F,U) f).tendsto.comp e
  apply Metric.tendsto_nhds.mpr
  intro ε h
  filter_upwards [Metric.tendsto_nhds.mp y _ (half_pos h),d.eventually m,
    t.eventually (Metric.tendstoUniformlyOn_iff.mp s _ (half_pos h))] with u z b j
  have v := j (u.1,U) b
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add (by rwa [dist_comm] : dist
    (observedValue l τ k u.2 M u.1 U) (limitValue l τ k M u.1 U) < ε/2) z).trans_eq
    (add_halves _))

lemma output_cap (g : ObservedTheory l τ k V) (w : Inside V M F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in band F, ∀ U, ‖observedValue l τ k u.2 M u.1 U‖ ≤ C := by
  obtain ⟨a,p,m⟩ := w
  obtain ⟨_,s,c,_⟩ := g a p M
  obtain ⟨K,e,f₀,t₀⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr m)
  have h := mem_interior_iff_mem_nhds.mp f₀
  have z := t₀.trans interior_subset
  have y : K ×ˢ (Set.univ : Set (Field M)) ⊆ ObservationDomain a V M := fun _ v => z v.1
  obtain ⟨C,d⟩ := (e.prod isCompact_univ).exists_bound_of_continuousOn (c.mono y)
  refine ⟨|C|+1,by positivity,?_⟩
  have j : Tendsto Prod.fst (band F) (𝓝 F) := tendsto_fst
  have t : Tendsto Prod.snd (band F) atTop := tendsto_snd
  filter_upwards [j.eventually h,t.eventually (Metric.tendstoUniformlyOn_iff.mp s 1 one_pos)]
    with u f v U
  have x : (u.1,U) ∈ K ×ˢ (Set.univ : Set (Field M)) := ⟨f,Set.mem_univ _⟩
  have b := v (u.1,U) (y x)
  rw [dist_comm,dist_eq_norm] at b
  exact (norm_le_norm_sub_add _ (limitValue l τ k M u.1 U)).trans
    (by linarith only [b,d _ x,le_abs_self C])

lemma output_meas (l : ℕ+) (τ : ℝ) (k : ℤ) (u : ℝ × ℕ) (M : Shape) :
    Continuous (observedValue l τ k u.2 M u.1) :=
  continuous_const.mul ((observed_continuous l τ k u.2 M).comp
    (continuous_const.prodMk continuous_id))

lemma probe_integral (l : ℕ+) (τ : ℝ) (k : ℤ) (u : ℝ × ℕ) (f : Field M → ℂ) :
    (outputLaw l τ k u.2 u.1 M).normalizedProbe f =
      ∫ U, f U * observedValue l τ k u.2 M u.1 U ∂prior M := by
  rw [Laws.normalizedProbe,Laws.probe,← integral_div]
  apply integral_congr_ae
  filter_upwards with U
  unfold observedValue
  rw [div_eq_mul_inv,mul_assoc,mul_comm ((outputLaw l τ k u.2 u.1 M).a U)]

lemma output_probe (g : ObservedTheory l τ k V) (w : Inside V M F)
    {J : ℝ × ℕ → Field M → ℂ} {Y : Field M → ℂ}
    (t : ∀ u, Continuous (J u))
    (v : ∀ U, Tendsto (fun u => J u U) (band F) (𝓝 (Y U)))
    {B : ℝ} (b : ∀ᶠ u in band F, ∀ U, ‖J u U‖ ≤ B) :
    Tendsto (fun u => (outputLaw l τ k u.2 u.1 M).normalizedProbe (J u)) (band F)
      (𝓝 (∫ U, Y U * limitValue l τ k M F U ∂prior M)) := by
  obtain ⟨C,_,h⟩ := output_cap g w
  haveI : (band F).IsCountablyGenerated := by unfold band; infer_instance
  simp only [probe_integral l τ k]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B*C)
    (Eventually.of_forall fun u => ((t u).mul (output_meas l τ k u M)).aestronglyMeasurable)
    ?_ (integrable_const _) (ae_of_all _ fun U => (v U).mul (output_point g w U))
  filter_upwards [h,b] with u x y
  filter_upwards with U
  rw [norm_mul]
  exact mul_le_mul (y U) (x U) (norm_nonneg _) ((norm_nonneg _).trans (y U))

lemma fixed_probe (g : ObservedTheory l τ k V) (w : Inside V M F)
    (J : Field M → ℂ) (t : Continuous J) :
    Tendsto (fun u => (outputLaw l τ k u.2 u.1 M).normalizedProbe J) (band F)
      (𝓝 (∫ U, J U * limitValue l τ k M F U ∂prior M)) := by
  obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn t.continuousOn
  exact output_probe g w (J:=fun _ => J) (fun _ => t) (fun _ => tendsto_const_nhds)
    (Eventually.of_forall fun _ U => b U (Set.mem_univ U))

#print axioms output_point
#print axioms output_cap
#print axioms output_meas
#print axioms probe_integral
#print axioms output_probe
#print axioms fixed_probe

end YMCS.Marked.XJ.Match.Compatible
