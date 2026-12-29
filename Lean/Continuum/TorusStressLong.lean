import TorusStressRead
/-! The force limit also works when the layer width grows, provided its physical thickness tends to zero. -/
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

def slopePanel (q : Mesh 1) (k : ℤ) (n u m j : ℕ) :=
  (panel q k u m j - panel q k n m j) / (q.a*u - q.a*n)

lemma slope_between (q : Mesh 1) (k : ℤ) (m j : ℕ) {n u : ℕ} (a : 0 < n) (b : n < u) :
    layer q k n m j ≤ slopePanel q k n u m j ∧ slopePanel q k n u m j ≤ layer q k u m j :=
  by
    have v := panel_axis q k m j
    have g := rise_hi (F:=fun i => panel q k i m j) v a b q.pos
    have d := rise_lo (F:=fun i => panel q k i m j) v a b q.pos
    unfold rise at g d
    unfold layer slopePanel
    exact ⟨g,d⟩

theorem slope_limit (f : Replicas.Profile k P) (w : Regular P)
    (d : Tendsto (fun i => (Q i).a) l (𝓝 0)) (p : 0 < t) (r : 0 < x) (s : 0 < y)
    (a : tracks (fun i => (Q i).a) l N t)
    (e : tracks (fun i => (Q i).a) l K t)
    (b : tracks (fun i => (Q i).a) l M x)
    (c : tracks (fun i => (Q i).a) l J y) (h : ∀ᶠ i in l, N i < K i) :
    Tendsto (fun i => slopePanel (Q i) k (N i) (K i) (M i) (J i)) l
      (𝓝 (force (rect P) t x y)) := by
  have v := ((many d a p 1).and h).mono fun i y₀ =>
    slope_between (Q i) k (M i) (J i) y₀.1 y₀.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (layer_limit (Q:=Q) f w d p r s a b c) (layer_limit (Q:=Q) f w d p r s e b c)
    (v.mono fun _ y₀ => y₀.1) (v.mono fun _ y₀ => y₀.2)

end YMCS.Marked.Stress
end
