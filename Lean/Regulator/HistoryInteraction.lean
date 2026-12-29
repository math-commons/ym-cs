import LocalInteraction
import FiniteStages
/-! Exponential localization of the two-probe differences for actual histories. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Continuation
variable {p : ℕ} {r y K : ℝ} {l : ℕ+}

lemma configuration (y : ℝ) (b : ListOf N p) (s : Finset (Fin p)) (t : Fin p → ℝ)
    (a : AngleSlot N) :
    input y b s (realAxes p t) a = ↑((y⁻¹ • spreadMap b s t) a) := by
  rw [spread_at,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,mul_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  change (t i : ℂ) * _ = ↑(y⁻¹ * (t i * unit (b i) a))
  by_cases e : b i = a
  · rw [if_pos e,unit,← e,Pi.single_eq_same,mul_one,mul_comm y⁻¹,Complex.ofReal_mul,Complex.ofReal_inv]
  · rw [if_neg e,unit,Pi.single_eq_of_ne (Ne.symm e),mul_zero,mul_zero,mul_zero,Complex.ofReal_zero]

lemma restrict (hy : 0 < y) (b : ListOf N p) (s : Finset (Fin p))
    {P : Field N → ℝ} (e : P =ᶠ[𝓝 1] F) {G : Dens N}
    (g : ∀ u, Box u → SeriesGradient.total G u = (normalizedAction β P (lift (atField y u)):ℂ)) :
    ∀ᶠ t in 𝓝 (0:Fin p → ℝ), (sample β F b s t : ℂ) =
      ∑ x, Hol.eval (G x) (input y b s (realAxes p t)) := by
  have a : Tendsto (fun t => lift (assemble N (spreadMap b s t))) (𝓝 0) (𝓝 1) := by
    have w := (cont_lift (M := N)).comp ((assemble N).continuous.comp (spreadMap b s).continuous)
    simpa [lift_zero] using! w.tendsto 0
  have c : Tendsto (fun t => y⁻¹ • spreadMap b s t) (𝓝 0) (𝓝 0) := by
    simpa using! ((spreadMap b s).continuous.const_smul y⁻¹).tendsto 0
  filter_upwards [a.eventually e,c.eventually boxes] with t h q
  have k := g _ q
  have v : atField y (y⁻¹ • spreadMap b s t) = assemble N (spreadMap b s t) := by
    rw [atField,map_smul,smul_smul,mul_inv_cancel₀ hy.ne',one_smul]
  rw [v,normalizedAction,h] at k
  refine k.symm.trans ?_
  unfold SeriesGradient.total
  exact sum_congr rfl fun x _ => by rw [funext (configuration y b s t)]; rfl

lemma rectangle (hy : 0 < y) (b : ListOf N p) (i j : Fin p) (G : Dens N)
    {z : Fin p → ℂ} (hz : ‖z‖ < y/(p+1:ℝ)) :
    AnalyticAt ℂ (fun w => ∑ x, rect y b i j w (Hol.eval (G x))) z := by
  have h (s : Finset (Fin p)) (x : Site N) :
      AnalyticAt ℂ (fun w => Hol.eval (G x) (input y b s w)) z :=
    (Hol.regular _ (close hy b s hz)).comp (input_analytic _ _ _ _)
  apply ContDiffAt.analyticAt
  apply ContDiffAt.sum
  intro x _
  exact ((((h _ x).sub (h _ x)).sub (h _ x)).add (h _ x)).contDiffAt

def AllPairs (p : ℕ) (ρ δ K β : ℝ) (F : Field N → ℝ) : Prop :=
  ∀ (b : ListOf N p) (i j : Fin p),
    Extension ρ (K * Real.exp (-δ * gap b i j)) (difference β F b i j)

lemma interaction {P : Field N → ℝ} (hr : 0 < r) (hk : 0 ≤ K) (hy : 0 < y)
    (proxy : Proxy hr.le K y β F P) (p : ℕ) :
    AllPairs p (y/(p+1:ℝ)) (r/2) (4 * volume (r/2) * K) β F := by
  obtain ⟨G,paid,modeled⟩ := proxy.disk
  intro b i j
  refine ⟨fun z => ∑ x, rect y b i j z (Hol.eval (G x)),?_,?_,?_⟩
  · intro z hz
    exact rectangle hy b i j G (by simpa using hz)
  · intro z hz
    exact aggregate hr hy b i j (by simpa using hz) hk paid
  have f (s) := restrict hy b s proxy.germ modeled
  filter_upwards [f univ, f (univ.erase i), f (univ.erase j), f ((univ.erase i).erase j)]
    with t a c d e
  change (↑(difference β F b i j t) : ℂ) = _
  simp only [difference,Pi.add_apply,Pi.sub_apply,Complex.ofReal_add,Complex.ofReal_sub,
    a,c,d,e,Function.comp_apply,rect,sum_add_distrib,sum_sub_distrib]

theorem per_pair (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m, ∃ y K : ℝ, 0 < y ∧ 0 ≤ K ∧
      ∀ {M : Shape} {β : ℝ} {C : Schur.Cov M} {F : Field M → ℝ},
        Inputs.Stage l τ m M β C F → ∀ p : ℕ, AllPairs p (y/(p+1:ℝ)) δ K β F := by
  obtain ⟨r,hr,h⟩ := finite hl ht
  refine ⟨_,half_pos hr,?_⟩
  intro m
  obtain ⟨K,y,hk,hy,u⟩ := h m
  have v := volume_nonneg (half_pos hr)
  refine ⟨_,_,hy,show 0 ≤ 4*volume (r/2)*K by positivity,?_⟩
  intro M β C F s
  obtain ⟨P,b⟩ := u s
  exact interaction hr hk hy b

theorem per_depth (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m, ∃ y K : ℝ, 0 < y ∧ 0 ≤ K ∧
      ∀ {M : Shape} {β : ℝ} {C : Schur.Cov M} {F : Field M → ℝ},
        Inputs.Stage l τ m M β C F → ∀ p : ℕ, Interaction p (y/(p+1:ℝ)) δ K β F := by
  obtain ⟨d,h,g⟩ := per_pair hl ht
  refine ⟨d,h,?_⟩
  intro m
  obtain ⟨y,K,hy,hk,u⟩ := g m
  exact ⟨_,_,hy,hk,fun x p b i j _ _ => u x p b i j⟩

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
