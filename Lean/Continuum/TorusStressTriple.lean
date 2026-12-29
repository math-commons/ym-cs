import TorusStressRate
/-! Three equally spaced cutoff times with exactly the same transverse counts and spacing. -/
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

def triple (F : ℕ → ℝ) (n w : ℕ) :=
  exp (F n + F (n+w+w) - 2 * F (n+w)) - 1

lemma triple_cancel (F : ℕ → ℝ) (a b : ℝ) (n w : ℕ) :
    triple (fun i => F i - ((i:ℝ)*a + b)) n w = triple F n w := by
  simp only [triple,Nat.cast_add]
  ring_nf

lemma tracks_add {A : ι → ℝ} (b : tracks A l N t) (d : tracks A l M u) :
    tracks A l (fun i => N i + M i) (t+u) := by
  exact (Tendsto.add b d).congr fun i => by simp [mul_add]

lemma triple_limit {A : ι → ℝ} (v : movingLimit A l G f) (p : 0 < t)
    (a : tracks A l N t) (b : tracks A l W 1) :
    Tendsto (fun i => triple (G i) (N i) (W i)) l (𝓝 (contrast f t)) := by
  have c := tracks_add a b
  have d := tracks_add c b
  rw [show t+1+1=t+2 by ring] at d
  have r := ((v _ p N a).add (v _ (by linarith : 0 < t+2) _ d)).sub
    ((v _ (by linarith : 0 < t+1) _ c).const_mul 2)
  exact (Real.continuous_exp.continuousAt.tendsto.comp r).sub_const 1

lemma centered_triple (q : Mesh 1) (k : ℤ) (a : 0 < n) (b : 0 < m) (c : 0 < j) :
    triple (fun i => panel q k i m j) n w =
      triple (fun i => leafLog (beta 1 q.a) k i m j) n w := by
  have d (r : ℕ) (v : 0 < r) :
      Torus.Vacuum.Forest.count (dim r m j) = (r:ℝ)*m*j :=
    dim_count ⟨r,v⟩ ⟨m,b⟩ ⟨j,c⟩
  simp only [triple,panel,ShortTrace.normalized,leafLog,d n a,d (n+w) (by omega),
    d (n+w+w) (by omega),Nat.cast_add]
  ring_nf

end YMCS.Marked.Stress
end
