import MixedRayExpansion
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}


namespace HighRay
open TwoFields (strip strip_coeff)
variable (G₀ : Series (Letter l M)) (hu : Box u) (hx : Box x)

include hu hx in
theorem subtract {q : ℂ} (a : Tendsto (fun t : ℝ =>
      (along u x G₀ t - along u x G₀ 0)/(t:ℂ)^2) (𝓝[≠] 0) (𝓝 q)) :
    along u x (strip 2 G₀) 1 = along u x G₀ 1 - along u x G₀ 0 - q := by
  let c : ℕ → ℂ := fun n => if n = 1 then along u x (layer G₀ 0) 1
    else if n = 2 then along u x (layer G₀ 1) 1 - q else 0
  have b : Jet.small 2 (Jet.poly 2 c) := by
    have e : Tendsto (fun t : ℝ => along u x (strip 2 G₀) t/(t:ℂ)^2)
        (𝓝[≠] 0) (𝓝 0) := vanish u x G₀ hu hx
    have g := (a.sub e).sub_const q
    rw [sub_zero,sub_self] at g
    refine g.congr' ?_
    have p : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    filter_upwards [p.abs.eventually (gt_mem_nhds (by simp : |(0:ℝ)| < 1)),self_mem_nhdsWithin]
      with t ht hn
    have v : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    rw [expansion u x G₀ hu hx (t := t) ht.le]
    norm_num [Jet.poly,c,sum_range_succ]
    field_simp
    ring
  have f := Jet.zero c b 1
  norm_num [Jet.poly,c,sum_range_succ] at f
  rw [expansion u x G₀ hu hx (by simp),Complex.ofReal_one,one_mul,one_pow,one_mul]
  rw [show along u x (layer G₀ 0) 1 = -(along u x (layer G₀ 1) 1 - q) from
    eq_neg_of_add_eq_zero_left f]
  abel

lemma strip_sum (d : ℕ) {I : Type} (s : Finset I) (V : I → Series (Letter l M)) :
    strip d (∑ i ∈ s, V i) = ∑ i ∈ s, strip d (V i) := by
  have e (n) (q : Finset I) (T : I → Series (Letter l M)) :
      AbsoluteSeries.entry n (∑ i ∈ q, T i) = ∑ i ∈ q, AbsoluteSeries.entry n (T i) := by
    induction q using Finset.induction_on with
    | empty =>
      rw [sum_empty,sum_empty,← UniformSpace.Completion.coe_zero,AbsoluteSeries.read]
      rfl
    | @insert i s h ih =>
      rw [sum_insert h,sum_insert h,AbsoluteSeries.add,ih]
  apply Degrees.same
  intro n
  rw [strip_coeff,e,e]
  simp only [strip_coeff]
  by_cases h : d < deg (TwoFields.high n) <;> simp [h]

include hu hx in
lemma eval_sum {I : Type} [Fintype I] (V : I → Series (Letter l M))
    {t : ℝ} (b : |t| ≤ 1) :
    along u x (∑ i, V i) t = ∑ i, along u x (V i) t := by
  simp only [along,eval_eq _ _ (both u _ hu (Degrees.inside x hx b)),map_sum]

end HighRay
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
