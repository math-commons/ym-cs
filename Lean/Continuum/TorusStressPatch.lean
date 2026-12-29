import TorusStressPanel
/-! Use a common spacing and reference for arbitrary moving integer rectangles. -/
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

def patch (q : Mesh 1) (n m j : ℕ) : Mesh 1 :=
  submesh q (max 2 n) (max 2 m) (max 2 j) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)

lemma patch_event (q : Mesh 1) (k : ℤ) (a : 2 ≤ n) (b : 2 ≤ m) (c : 2 ≤ j) :
    lengths (patch q n m j) = cell (q.a*n) (q.a*m) (q.a*j) ∧
    panel q k n m j = balance (patch q n m j) k 1 := by
  have r : patch q n m j = submesh q n m j a b c := by
    simp only [patch,submesh,max_eq_right a,max_eq_right b,max_eq_right c]
  rw [r]
  refine ⟨?_,panel_eq _ _ a b c⟩
  funext i
  fin_cases i <;> simp [lengths,submesh,dim,ObservationGrid.cell,Bridge.Chart.length,
    max_eq_right (show 1 ≤ n by omega),max_eq_right (show 1 ≤ m by omega),
    max_eq_right (show 1 ≤ j by omega)]

lemma patch_data (d : Tendsto (fun i => (Q i).a) l (𝓝 0))
    (p : 0 < t) (r : 0 < x) (s : 0 < y)
    (a : tracks (fun i => (Q i).a) l N t)
    (b : tracks (fun i => (Q i).a) l M x)
    (c : tracks (fun i => (Q i).a) l J y) (k : ℤ) :
    Tendsto (fun i => patch (Q i) (N i) (M i) (J i)) l (approach thermalNode (cell t x y)) ∧
    ∀ᶠ i in l, panel (Q i) k (N i) (M i) (J i) =
      balance (patch (Q i) (N i) (M i) (J i)) k 1 := by
  have e := (many d a p 2).and ((many d b r 2).and (many d c s 2))
  have g := cell_limit a b c
  refine ⟨tendsto_comap_iff.mpr ((d.prodMk_nhds g).congr' ?_),?_⟩
  · filter_upwards [e] with i u
    exact Prod.ext rfl (patch_event (Q i) k u.1 u.2.1 u.2.2).1.symm
  exact e.mono fun i u => (patch_event (Q i) k u.1 u.2.1 u.2.2).2

end YMCS.Marked.Stress
end
