import TorusStressLengths
/-! First derivatives from normalized shape convergence. The step can be just one lattice layer. -/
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

variable {F : ℕ → ℝ} {n m j : ℕ}

variable {A : ι → ℝ} {N M : ι → ℕ} {B : ι → ℕ → ℝ}

def movingLimit (A : ι → ℝ) (l : Filter ι) (B : ι → ℕ → ℝ) (f : ℝ → ℝ) :=
  ∀ t : ℝ, 0 < t → ∀ N, tracks A l N t → Tendsto (fun i => B i (N i)) l (𝓝 (f t))

theorem rise_limit (a : Tendsto A l (𝓝 0)) (b : ∀ i, 0 < A i)
    (e : ∀ i, AxisTrace (B i)) (w : movingLimit A l B f)
    (p : 0 < t) (h : tracks A l N t) (d : HasDerivAt f z t) :
    Tendsto (fun i => rise (B i) (N i)/A i) l (𝓝 z) := by
  have v : Tendsto (fun i => A i * N i) l (𝓝 t) := h
  have g := w t p N h
  apply from_secants p d
  · intro u q j
    have r := ticks_limit b a q
    refine ⟨_,(g.sub (w _ q _ r)).div (v.sub r) (sub_ne_zero.mpr j.ne'),?_⟩
    filter_upwards [ordered b r h j] with i y
    exact rise_lo (e i) (roundSize u (A i)).pos y (b i)
  intro u j
  have q := p.trans j
  have r := ticks_limit b a q
  have r' : Tendsto (fun i => A i * ticks A u i) l (𝓝 u) := r
  refine ⟨_,((w _ q _ r).sub g).div (r'.sub v) (sub_ne_zero.mpr j.ne'),?_⟩
  filter_upwards [ordered b h r j,many a h p 1] with i y i₀
  exact rise_hi (e i) i₀ y (b i)

end YMCS.Marked.Stress
end
