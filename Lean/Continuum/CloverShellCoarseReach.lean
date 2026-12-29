import CloverShellCoarseStretch
import CloverShellCoarseCriterion
/-! A sublinear change of the time count preserves the physical thermal limit along any filter. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable {J : ι → ℕ} {v w : ι → Fin n → Index} {h l : ℕ} {θ : ℝ} {z : ℂ}

def Tiny (F : Filter ι) (o : ι → Mesh 1) (J : ι → ℕ) :=
  Tendsto (fun q => (o q).a*J q) F (𝓝 0)

lemma stretch_limit (a : Tendsto o F (approach thermalNode L)) (u : Tiny F o J) :
    Tendsto (fun q => stretch (o q) (J q)) F (approach thermalNode L) := by
  have y := tendsto_comap_iff.mp a
  refine tendsto_comap_iff.mpr (y.fst_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun d => ?_))
  have t := tendsto_pi_nhds.mp y.snd_nhds d
  change Tendsto (fun q => (o q).a * (((stretch (o q) (J q)).sides d).val:ℝ)) F (𝓝 (L d))
  change Tendsto (fun q => (o q).a * (((o q).sides d).val:ℝ)) F (𝓝 (L d)) at t
  by_cases e : d = 2
  · simpa only [stretch_len,if_pos e,Nat.cast_add,mul_add,add_zero] using t.add u
  simpa only [stretch_len,if_neg e,Nat.add_zero] using t

lemma path_small {M : Mesh 1 → ℕ} (a : Tendsto o F (approach thermalNode L))
    (t : SparseScale L M n h) (e : NearStride (M ∘ o) J) : Tiny F o J := by
  obtain ⟨k,w⟩ := e
  have g := (t.small.2.comp a).const_mul (k:ℝ)
  rw [mul_zero] at g
  refine squeeze_zero (fun q => mul_nonneg (o q).pos.le (by positivity)) (fun q => ?_) g
  simp only [Function.comp_apply]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (o q).pos.le
  exact_mod_cast w q
end Unpaired

end YMCS.Marked.Shell
end
