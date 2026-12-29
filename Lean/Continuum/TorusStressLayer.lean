import TorusStressPatch
/-! Insert one complete sheet of sites. The difference of the two relative log traces has a pointwise physical limit. -/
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

def layer (q : Mesh 1) (k : ℤ) (n m j : ℕ) :=
  (panel q k (n+1) m j - panel q k n m j) / q.a

lemma panel_limit (f : Replicas.Profile k P) (d : Tendsto (fun i => (Q i).a) l (𝓝 0))
    (r : 0 < x) (s : 0 < y)
    (b : tracks (fun i => (Q i).a) l M x)
    (c : tracks (fun i => (Q i).a) l J y) :
    movingLimit (fun i => (Q i).a) l (fun i n => panel (Q i) k n (M i) (J i))
      (fun t => rect P t x y) := by
  intro t p N a
  obtain ⟨v,g⟩ := patch_data d p r s a b c k
  exact ((f.2 _ (cell_live p r s)).comp v).congr' (g.mono fun _ i => i.symm)

theorem layer_limit (f : Replicas.Profile k P) (w : Regular P)
    (d : Tendsto (fun i => (Q i).a) l (𝓝 0)) (p : 0 < t) (r : 0 < x) (s : 0 < y)
    (a : tracks (fun i => (Q i).a) l N t)
    (b : tracks (fun i => (Q i).a) l M x)
    (c : tracks (fun i => (Q i).a) l J y) :
    Tendsto (fun i => layer (Q i) k (N i) (M i) (J i)) l (𝓝 (force (rect P) t x y)) :=
  rise_limit (B:=fun i n => panel (Q i) k n (M i) (J i)) (f:=fun v => rect P v x y) d (fun i => (Q i).pos) (fun i => panel_axis (Q i) k (M i) (J i))
    (panel_limit (Q:=Q) (M:=M) (J:=J) f d r s b c) p a (force_at w.trace p r s)

end YMCS.Marked.Stress
end
