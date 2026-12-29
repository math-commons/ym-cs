import TorusStressLoss
/-! The adaptively chosen widths shrink and the left and right signed secants recover the same value. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

variable {B F : ι → ℝ → ℝ} {M : ι → ℝ}
variable {N : ι → ℕ} {H : ι → ℝ}

def band (f : ℝ → ℝ) (z : ℝ) (N : ℕ) := span (pickIndex (loss f z) N)

lemma band_pos (f : ℝ → ℝ) (z : ℝ) (N : ℕ) : 0 < band f z N := span_pos _

lemma band_lt (f : ℝ → ℝ) (z : ℝ) (N : ℕ) : band f z N < 1 := span_lt _

def Agrees (l : Filter ι) (B : ι → ℝ → ℝ) (H : ι → ℝ) (z : ℝ) : Prop :=
  (∀ i, 0 < H i ∧ H i < 1) ∧ Tendsto H l (𝓝 0) ∧
    Tendsto (fun i => chord (B i) (1-H i)) l (𝓝 z) ∧
    Tendsto (fun i => chord (B i) (1+H i)) l (𝓝 z)

lemma fixed_losses (c : ∀ᶠ u in 𝓝 (1:ℝ), Tendsto (fun i => B i u) l (𝓝 (f u)))
    (m : Tendsto M l (𝓝 z)) :
    ∀ᶠ n in atTop, Tendsto (fun i => loss (B i) (M i) n) l (𝓝 (loss f z n)) := by
  have y := c.self_of_nhds
  have e := ends_limit
  filter_upwards [(e.1.mono_right nhdsWithin_le_nhds).eventually c,
    (e.2.mono_right nhdsWithin_le_nhds).eventually c] with n a b
  exact (tendsto_const_nhds.add ((((a.sub y).div_const _).sub m).abs)).add
    ((((b.sub y).div_const _).sub m).abs)

lemma MeanLimit.loss (w : MeanLimit l B z) (m : Tendsto M l (𝓝 z)) (r : Tendsto N l atTop) :
    Tendsto (fun i => Stress.loss (B i) (M i)
      (pickIndex (Stress.loss (B i) (M i)) (N i))) l (𝓝 0) := by
  obtain ⟨f,d,c⟩ := w
  exact chosen_limit (fun i n => (loss_pos _ _ n).le) r (loss_limit d) (fixed_losses c m)

end YMCS.Marked.Stress
end
