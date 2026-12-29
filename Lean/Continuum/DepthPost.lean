import DepthTogether
import DepthRelative
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
noncomputable section
namespace YMCS.Variation.Depth
variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {n p : ℕ}

variable {x x' : ℕ → F → G} {y y' : ℕ → E → F} {z z' : ℕ → E → G}

lemma Together.constant {s t : ℕ → F} (a : Joint s t) :
    Together (fun i (_ : E) => s i) (fun i (_ : E) => t i) := by
  refine ⟨fun _ => contDiffAt_const,fun _ => contDiffAt_const,?_⟩
  intro n k _ v
  cases k with
  | zero => simpa only [dAt,iteratedFDeriv_zero_apply] using a
  | succ k =>
    simp only [dAt,iteratedFDeriv_succ_const]
    exact Joint.const _

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ E] in
lemma Together.postBase (a : Together y y') {v : F}
    (r : ∀ i, y i 0 = v) (s : ∀ i, y' i 0 = v)
    {f : F → G} (b : ContDiffAt ℝ ω f v) :
    Together (fun i => f ∘ y i) (fun i => f ∘ y' i) :=
  a.postAt (tendsto_const_nhds.congr fun i => (r i).symm)
    (tendsto_const_nhds.congr fun i => (s i).symm) b
    (fun i => by rw [r i]; exact b) (fun i => by rw [s i]; exact b)

lemma Together.pre (a : Together y y') {f : G → E} (b : ContDiffAt ℝ ω f 0) (c : f 0 = 0) :
    Together (fun i => y i ∘ f) (fun i => y' i ∘ f) :=
  a.comp (Together.same b) (fun _ => c) (fun _ => c)

lemma Together.freeze (a : Together y y') :
    Together (fun i (_ : E) => y i 0) (fun i (_ : E) => y' i 0) :=
  a.pre contDiffAt_const rfl

variable {f g u v : ℕ → E → ℂ}

omit [FiniteDimensional ℝ E] in
lemma Together.times (a : Together f g) (b : Together u v) :
    Together (fun i x => f i x * u i x) (fun i x => g i x * v i x) :=
  (a.prod b).post (contDiff_fst.mul contDiff_snd)

omit [FiniteDimensional ℝ E] in
lemma Together.difference (a : Together f g) (b : Together u v) :
    Together (fun i x => f i x - u i x) (fun i x => g i x - v i x) :=
  (a.prod b).post (contDiff_fst.sub contDiff_snd)

omit [FiniteDimensional ℝ E] in
lemma Together.inverse (a : Together f g) {b : ℂ} (h : b ≠ 0)
    (r : ∀ i, f i 0 = b) (s : ∀ i, g i 0 = b) :
    Together (fun i x => (f i x)⁻¹) (fun i x => (g i x)⁻¹) :=
  a.postBase r s (contDiffAt_id.inv h)

omit [FiniteDimensional ℝ E] in
lemma Together.logarithm (a : Together f g) {u v : ℕ → E → ℂ}
    (r : SmoothAtZero u) (s : SmoothAtZero v)
    (p : Origin u) (q : Origin v)
    (w : ∀ i, f i =ᶠ[𝓝 0] Complex.exp ∘ u i) (t : ∀ i, g i =ᶠ[𝓝 0] Complex.exp ∘ v i) :
    Together u v := by
  have l : ContDiffAt ℝ ω Complex.log 1 :=
    (analyticAt_clog Complex.one_mem_slitPlane).contDiffAt.restrict_scalars ℝ
  have e {x y : E → ℂ} (c : ContDiffAt ℝ ω y 0) (d : y 0 = 0)
      (h : x =ᶠ[𝓝 0] Complex.exp ∘ y) : Complex.log ∘ x =ᶠ[𝓝 0] y := by
    filter_upwards [h,c.continuousAt.norm.tendsto.eventually (gt_mem_nhds
      (show ‖y 0‖ < 1 by simp [d]))] with z hz k
    rw [Function.comp_apply,hz,Function.comp_apply]
    exact YMCS.SignedCover.TiltDisk.log_small k.le
  exact (a.postBase (fun i => by rw [(w i).self_of_nhds,Function.comp_apply,p i,Complex.exp_zero])
    (fun i => by rw [(t i).self_of_nhds,Function.comp_apply,q i,Complex.exp_zero]) l).congr
    (fun i => e (r i) (p i) (w i)) (fun i => e (s i) (q i) (t i))
end YMCS.Variation.Depth
end
