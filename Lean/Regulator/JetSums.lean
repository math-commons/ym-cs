import ProbeJets
/-! Prices add under summation without a constant per summand. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff
noncomputable section
namespace YMCS.Pointwise
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : E → F} {I : Type} {v : I → E} {d : Prop} {U V : ℝ}

lemma plus (a : ContDiffAt ℝ ω f 0) (b : ContDiffAt ℝ ω g 0) (u : E) :
    slope (fun x => f x + g x) u =ᶠ[𝓝 0] fun x => slope f u x + slope g u x := by
  filter_upwards [a.eventually (by simp),b.eventually (by simp)] with x d e
  exact DFunLike.congr_fun (((d.differentiableAt (by simp)).hasFDerivAt.add
    (e.differentiableAt (by simp)).hasFDerivAt).fderiv) u

lemma minus (a : ContDiffAt ℝ ω f 0) (u : E) :
    slope (fun x => -f x) u =ᶠ[𝓝 0] fun x => -slope f u x := by
  filter_upwards [a.eventually (by simp)] with x d
  exact DFunLike.congr_fun ((d.differentiableAt (by simp)).hasFDerivAt.neg.fderiv) u

namespace Jets
theorem add (a : Jets d v f U) (b : Jets d v g V) :
    Jets d v (fun x => f x + g x) (U+V) := by
  refine ⟨a.reg.add b.reg,(norm_add_le _ _).trans (add_le_add a.value b.value),fun i => ?_,fun h i j => ?_⟩
  · rw [(plus a.reg b.reg _).self_of_nhds]
    exact (norm_add_le _ _).trans (add_le_add (a.one _) (b.one _))
  · rw [(same (plus a.reg b.reg _) _).self_of_nhds,
      (plus (analytic_slope a.reg _) (analytic_slope b.reg _) _).self_of_nhds]
    exact (norm_add_le _ _).trans (add_le_add (a.two h _ _) (b.two h _ _))

theorem neg (a : Jets d v f U) : Jets d v (fun x => -f x) U := by
  refine ⟨a.reg.neg,by simpa using a.value,fun i => ?_,fun h i j => ?_⟩
  · rw [(minus a.reg _).self_of_nhds,norm_neg]
    exact a.one _
  · rw [(same (minus a.reg _) _).self_of_nhds,
      (minus (analytic_slope a.reg _) _).self_of_nhds,norm_neg]
    exact a.two h _ _

theorem sub (a : Jets d v f U) (b : Jets d v g V) :
    Jets d v (fun x => f x - g x) (U+V) := by
  simp_rw [sub_eq_add_neg]
  exact a.add b.neg

theorem sum {J : Type} [Fintype J] {h : J → E → F} {A : J → ℝ}
    (a : ∀ i, Jets d v (h i) (A i)) :
    Jets d v (fun x => ∑ i, h i x) (∑ i, A i) := by
  classical
  suffices ∀ s : Finset J, Jets d v (fun x => ∑ i ∈ s, h i x) (∑ i ∈ s, A i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (zero (v := v) (d := d) (F := F))
  | @insert i s h ih =>
    simp_rw [sum_insert h]
    exact (a i).add ih
end Jets
end YMCS.Pointwise
end
