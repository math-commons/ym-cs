import TorusStressAfter
/-! A single mesh tolerance works around a compact family, including perturbations of the spatial counts and the unit time length. -/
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
variable {S : Spectrum (rect P)} {z₀ : ℝ × ℝ} {V : Region}

def centerNode (w : ℝ × ℝ) := ((0:ℝ),cell 1 w.1 w.2)

def FitsAt (G : Mesh 1 → Prop) (w : ℝ × ℝ) (ε : ℝ) : Prop :=
  ∀ q : Mesh 1, dist (thermalNode q) (centerNode w) < ε → G q

def Tube (V : Region) (G : Mesh 1 → Prop) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ w ∈ V, FitsAt G w ε

lemma centers (w : ℝ × ℝ) : ContinuousAt centerNode w :=
  tendsto_const_nhds.prodMk_nhds
    (cell_limit tendsto_const_nhds continuous_fst.continuousAt continuous_snd.continuousAt)

lemma tube_iff (c : IsCompact V) (G : Mesh 1 → Prop) :
    Tube V G ↔ ∀ w ∈ V, ∀ᶠ q in cutFilter w.1 w.2 1, G q := by
  constructor
  · rintro ⟨ε,p,a⟩ w e
    have d : Tendsto (thermalNode (R:=1)) (cutFilter w.1 w.2 1) (𝓝 (centerNode w)) :=
      tendsto_comap
    exact (Metric.tendsto_nhds.mp d ε p).mono fun q g => a w e q g
  intro a
  refine compact_lower (G:=FitsAt G) c (fun _ _ _ _ b h q u => h q (u.trans_le b)) ?_
  intro w e
  have j := eventually_comap.mp (a w e)
  obtain ⟨r,p,u⟩ := Metric.mem_nhds_iff.mp j
  refine ⟨r/2,half_pos p,?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp (centers w).tendsto _ (half_pos p)).filter_mono
    nhdsWithin_le_nhds] with z b q v
  have n : dist (thermalNode q) (centerNode w) < r :=
    (dist_triangle _ (centerNode z) _).trans_lt ((add_lt_add v b).trans_eq (add_halves _))
  exact u n q rfl

end YMCS.Marked.Stress
end
