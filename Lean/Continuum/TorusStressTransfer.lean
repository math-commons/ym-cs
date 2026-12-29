import TorusStressSampling
/-! Convergence in absolute sum for the full ordered spectrum encoded by the actual signed lattice traces. -/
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

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Real Five.Exterior
variable {X : ℕ → ℝ} {A : ι → ℝ} {B : ι → ℕ → ℝ} {Y : ι → ℕ → ℝ}

def layerList (q : Mesh 1) (k : ℤ) (n m j : ℕ) := sampledPower (stepList q k m j) n

theorem transfer_move (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (d : Tendsto (fun i => (Q i).a) l (𝓝 0)) (p : 0 < t) (r : 0 < x) (s : 0 < y)
    (a : tracks (fun i => (Q i).a) l N t)
    (b : tracks (fun i => (Q i).a) l M x)
    (c : tracks (fun i => (Q i).a) l J y) :
    ListLimit l (fun i => layerList (Q i) k (N i) (M i) (J i)) (atTime (S.L x y) t) :=
  (power_motion d (panel_limit (Q:=Q) f d r s b c)
    (fun i => step_valid (Q i) k (M i) (J i)) (S.heat _ _ r s) p a).total

def thermalList (k : ℤ) (q : Mesh 1) :=
  layerList q k (q.sides 2).val (q.sides 0).val (q.sides 1).val

theorem transfer_limit (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (p : 0 < t) (r : 0 < x) (s : 0 < y) :
    ListLimit (approach thermalNode (cell t x y)) (thermalList k) (atTime (S.L x y) t) := by
  obtain ⟨d,v⟩ := mesh_axes (cell t x y)
  have b := tendsto_pi_nhds.mp v
  exact transfer_move (Q:=id) (N:=fun q => (q.sides 2).val)
    (M:=fun q => (q.sides 0).val) (J:=fun q => (q.sides 1).val)
    f S d p r s (b 2) (b 0) (b 1)

theorem actual_transfer (k : ℤ) :
    ∃ P, Regular P ∧ Replicas.Profile k P ∧ ∃ S : Spectrum (rect P),
      ∀ t x y, 0 < t → 0 < x → 0 < y →
        ListLimit (approach thermalNode (cell t x y)) (thermalList k) (atTime (S.L x y) t) := by
  obtain ⟨P,h,f⟩ := actual k
  obtain ⟨S⟩ := spectra h.trace
  exact ⟨P,h,f,S,fun _ _ _ => transfer_limit f S⟩

end YMCS.Marked.Stress
end
