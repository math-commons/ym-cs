import TorusStressLog
import TorusStressLong
/-! Two independent accepted normalizations can be compared across even the thinnest allowed layer. -/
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

def massLog (q : Mesh 1) (k : ℤ) (R : Selection) (n m j : ℕ) :=
  acceptedLog k R (patch q n m j)

def measured (q : Mesh 1) (k : ℤ) (R : Selection) (n m j : ℕ) :=
  massLog q k R n m j - (n:ℝ)*m*j*offset q k

lemma diff_measured (q : Mesh 1) (k : ℤ) (R : Selection)
    (a : 2 ≤ n) (b : 2 ≤ m) (c : 2 ≤ j) :
    measured q k R n m j - panel q k n m j = logError k R (patch q n m j) := by
  have u : Vacuum.Forest.count (dim n m j) = (n:ℝ)*m*j :=
    dim_count ⟨n,by omega⟩ ⟨m,by omega⟩ ⟨j,by omega⟩
  have l : physicalLog 1 k (patch q n m j) = leafLog (beta 1 q.a) k n m j := by
    simp only [physicalLog,leafLog,patch,submesh,max_eq_right a,max_eq_right b,max_eq_right c]
  rw [measured,massLog,panel,ShortTrace.normalized,u,logError,l,leafLog]
  ring

lemma measured_error (g : Reliable k R)
    (d : Tendsto (fun i => (Q i).a) l (𝓝 0)) (p : 0 < t) (r : 0 < x) (s : 0 < y)
    (a : tracks (fun i => (Q i).a) l N t)
    (b : tracks (fun i => (Q i).a) l M x)
    (c : tracks (fun i => (Q i).a) l J y) :
    Tendsto (fun i => (measured (Q i) k R (N i) (M i) (J i) -
      panel (Q i) k (N i) (M i) (J i)) / (Q i).a) l (𝓝 0) := by
  refine ((log_scale g (cell_live p r s)).comp (patch_data d p r s a b c k).1).congr' ?_
  filter_upwards [many d a p 2,many d b r 2,many d c s 2] with i y₀ l₀ z₀
  rw [diff_measured _ _ _ y₀ l₀ z₀]
  rfl

end YMCS.Marked.Stress
end
