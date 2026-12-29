import TorusStressTriple
/-! The three-time signal uses raw finite signed traces. No evaluation at a reference cube is needed. -/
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
open Shell Shell.LocalPhase
variable {R : Selection} {o : ℕ+} {θ τ : ℝ}
variable {W : ι → ℕ} {w : ℕ}
open Real
variable {G : ι → ℕ → ℝ}

def rawSignal (q : Mesh 1) (k : ℤ) (n w m j : ℕ) :=
  triple (fun i => leafLog (beta 1 q.a) k i m j) n w

theorem raw_limit (f : Replicas.Profile k P)
    (d : Tendsto (fun i => (Q i).a) l (𝓝 0)) (p : 0 < t) (r : 0 < x) (s : 0 < y)
    (a : tracks (fun i => (Q i).a) l N t)
    (b : tracks (fun i => (Q i).a) l M x)
    (c : tracks (fun i => (Q i).a) l J y)
    (v : tracks (fun i => (Q i).a) l W 1) :
    Tendsto (fun i => rawSignal (Q i) k (N i) (W i) (M i) (J i)) l
      (𝓝 (contrast (fun u => rect P u x y) t)) := by
  refine (triple_limit (panel_limit (Q:=Q) f d r s b c) p a v).congr' ?_
  filter_upwards [many d a p 1,many d b r 1,many d c s 1] with i e g h
  exact centered_triple (Q i) k e g h

def cutSignal (k : ℤ) (q : Mesh 1) :=
  rawSignal q k (q.sides 2).val q.ref.val (q.sides 0).val (q.sides 1).val

theorem cut_limit (f : Replicas.Profile k P) (p : 0 < t) (r : 0 < x) (s : 0 < y) :
    Tendsto (cutSignal k) (approach thermalNode (cell t x y))
      (𝓝 (contrast (fun u => rect P u x y) t)) := by
  obtain ⟨d,g⟩ := mesh_axes (cell t x y)
  have v := tendsto_pi_nhds.mp g
  exact raw_limit (Q:=id) (N:=fun q => (q.sides 2).val) (W:=fun q => q.ref.val)
    (M:=fun q => (q.sides 0).val) (J:=fun q => (q.sides 1).val)
    f d p r s (v 2) (v 0) (v 1) (old_length tendsto_id)

end YMCS.Marked.Stress
end
