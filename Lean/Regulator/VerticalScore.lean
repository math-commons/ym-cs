import RayHessian
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter Topology Set
open scoped ContDiff
namespace YMCS.Stationary
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def score (f : E × F → ℝ) (p : E × F) := fderiv ℝ (fun v => f (p.1,v)) p.2

lemma fiber {f : E × F → ℝ} {p : E × F} (h : ContDiffAt ℝ ω f p) :
    ContDiffAt ℝ ω (fun v => f (p.1,v)) p.2 :=
  h.comp (f := fun v => (p.1,v)) p.2 (contDiffAt_const.prodMk contDiffAt_id)

lemma regular_score {f : E × F → ℝ} {p : E × F} (h : ContDiffAt ℝ ω f p) :
    ContDiffAt ℝ ω (score f) p := by
  have d : ContDiffAt ℝ ω (fun q : (E × F) × F => f (q.1.1,q.2)) (p,p.2) :=
    h.comp (f := fun q : (E × F) × F => (q.1.1,q.2)) _ (by fun_prop)
  exact ContDiffAt.fderiv (f := fun p : E × F => fun v => f (p.1,v))
    (g := Prod.snd) d contDiffAt_snd (by simp)

def block (f : E × F → ℝ) (p : E × F) :=
  fderiv ℝ (score f) p ∘L ContinuousLinearMap.inr ℝ E F

lemma vertical {f : E × F → ℝ} {p : E × F} (h : ContDiffAt ℝ ω f p) :
    fderiv ℝ (fderiv ℝ (fun v => f (p.1,v))) p.2 = block f p := by
  have hd := ((regular_score h).differentiableAt (by simp)).hasFDerivAt
  exact (hd.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv

variable [FiniteDimensional ℝ F]

lemma nonsingular (H : F →L[ℝ] F →L[ℝ] ℝ)
    (h : ∀ x : F, x ≠ 0 → 0 < H x x) : H.IsInvertible := by
  have inj : Function.Injective H.toLinearMap := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro x hx
    have e : H x = 0 := hx
    by_contra hn
    have t := h x hn
    simp [e] at t
  have dim : Module.finrank ℝ F = Module.finrank ℝ (F →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ F).toLinearEquiv.finrank_eq
  exact ⟨(H.toLinearMap.linearEquivOfInjective inj dim).toContinuousLinearEquiv,rfl⟩

theorem unique_score [CompleteSpace E] {f : E × F → ℝ} (h : ContDiffAt ℝ ω f 0) (z : score f 0 = 0)
    (hpos : ∀ x : F, x ≠ 0 → ∃ Q : ℝ, 0 < Q ∧
      Tendsto (fun t : ℝ => 2*(f (0,t • x) - f 0)/t^2) (𝓝[≠] 0) (𝓝 Q)) :
    ∃ g : E → F, g 0 = 0 ∧ ContDiffAt ℝ ω g 0 ∧
      (∀ᶠ p in 𝓝 0, score f p = 0 ↔ g p.1 = p.2) ∧
      ∀ᶠ x in 𝓝 0, score f (x,g x) = 0 := by
  have reg := regular_score h
  have ok := nonsingular (block f 0) (by
    intro x hx
    obtain ⟨Q,hq,t⟩ := hpos x hx
    rw [← vertical h]
    exact (tendsto_nhds_unique (ray (fiber h) z x) t).symm ▸ hq)
  refine ⟨reg.implicitFunction (by simp) ok,reg.implicitFunction_apply_self _ _,
    reg.contDiffAt_implicitFunction _ _,?_,?_⟩
  · exact (reg.eventually_apply_eq_iff_implicitFunction (by simp) ok).mono fun p hp =>
      by rw [z] at hp; exact hp
  · exact (reg.eventually_apply_implicitFunction (by simp) ok).mono fun x hx => hx.trans z

end
end YMCS.Stationary
