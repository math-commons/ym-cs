import TorusStressPersistence
/-! At each pair of positive spatial sides, all heat moments vary continuously through changes of shape. -/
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

open Five.Exterior Real
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}

abbrev Region := Set (ℝ × ℝ)

def spatial : Region := Set.Ioi 0 ×ˢ Set.Ioi 0

lemma spatial_open : IsOpen spatial := isOpen_Ioi.prod isOpen_Ioi

variable {S : Spectrum (rect P)} {z₀ : ℝ × ℝ} {V : Region}

def atShape (S : Spectrum (rect P)) (w : ℝ × ℝ) := S.L w.1 w.2

def groundCount (S : Spectrum (rect P)) (w : ℝ × ℝ) := multiplicity (atShape S w)

def along (P : Period → ℝ) (w : ℝ × ℝ) := slice P w.1 w.2

lemma family_at (h : Regular P) (S : Spectrum (rect P)) (e : z₀ ∈ spatial) :
    HeatFamily (𝓝 z₀) (along P) (atShape S) (along P z₀) (atShape S z₀) := by
  refine ⟨S.heat _ _ e.1 e.2,?_,fun t p => ?_⟩
  · filter_upwards [spatial_open.mem_nhds e] with w v
    exact S.heat _ _ v.1 v.2
  exact h.values p e.1 e.2 tendsto_const_nhds
    continuous_fst.continuousAt continuous_snd.continuousAt

def stableShapes (S : Spectrum (rect P)) : Region :=
  {w | w ∈ spatial ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ᶠ v in 𝓝 w, Beyond (atShape S v) μ}

lemma stable_iff (h : Regular P) (S : Spectrum (rect P)) (e : z₀ ∈ spatial) :
    z₀ ∈ stableShapes S ↔ ∀ᶠ w in 𝓝 z₀, groundCount S w = groundCount S z₀ :=
  (and_iff_right e).trans (family_at h S e).stable

lemma stable_open (S : Spectrum (rect P)) : IsOpen (stableShapes S) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨e,μ,p,b⟩
  filter_upwards [spatial_open.mem_nhds e,eventually_eventually_nhds.mpr b] with w a c
  exact ⟨a,μ,p,c⟩

end YMCS.Marked.Stress
end
