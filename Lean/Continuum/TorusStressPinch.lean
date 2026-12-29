import TorusStressDeep
import CloverResponseFeedback
/-! Compare a derivative candidate to fixed signed secants. The inequalities may have errors vanishing only after the cutoff limit. -/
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

def chord (f : ℝ → ℝ) (x : ℝ) := (f x - f 1) / (x-1)

def Pinch (l : Filter ι) (B : ι → ℝ → ℝ) (M : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∀ᶠ u in 𝓝[<] (1:ℝ), ∀ᶠ i in l, chord (B i) u ≤ M i + ε) ∧
    (∀ᶠ u in 𝓝[>] (1:ℝ), ∀ᶠ i in l, M i ≤ chord (B i) u + ε)

def MeanLimit (l : Filter ι) (B : ι → ℝ → ℝ) (z : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, HasDerivAt f z 1 ∧
    ∀ᶠ u in 𝓝 (1:ℝ), Tendsto (fun i => B i u) l (𝓝 (f u))

lemma MeanLimit.chords (w : MeanLimit l B z) :
    ∃ f : ℝ → ℝ, Tendsto (chord f) (𝓝[≠] (1:ℝ)) (𝓝 z) ∧
    ∀ᶠ u in 𝓝 (1:ℝ), Tendsto (fun i => chord (B i) u) l (𝓝 (chord f u)) := by
  obtain ⟨f,d,p⟩ := w
  refine ⟨f,?_,?_⟩
  · exact (hasDerivAt_iff_tendsto_slope.mp d).congr fun u => slope_def_field f 1 u
  filter_upwards [p] with u e
  exact (e.sub p.self_of_nhds).div_const _

theorem MeanLimit.read (w : MeanLimit l B z) (d : Pinch l B M) :
    Tendsto M l (𝓝 z) := by
  obtain ⟨f,a,b⟩ := w.chords
  apply tendsto_order.2
  constructor
  · intro r hr
    let ε := (z-r)/3
    obtain ⟨u,j,e,g⟩ := ((a.mono_left (nhdsLT_le_nhdsNE 1) |>.eventually
      (lt_mem_nhds (show r+ε < z by unfold ε; linarith))).and
        ((b.filter_mono nhdsWithin_le_nhds).and (d ε (by unfold ε; linarith)).1)).exists
    filter_upwards [e.eventually (lt_mem_nhds j),g] with i v s
    linarith
  intro r hr
  let ε := (r-z)/3
  obtain ⟨u,j,e,g⟩ := ((a.mono_left (nhdsGT_le_nhdsNE 1) |>.eventually
    (gt_mem_nhds (show z < r-ε by unfold ε; linarith))).and
      ((b.filter_mono nhdsWithin_le_nhds).and (d ε (by unfold ε; linarith)).2)).exists
  filter_upwards [e.eventually (gt_mem_nhds j),g] with i v s
  linarith

end YMCS.Marked.Stress
end
