import TorusStressImprove
/-! Two signed traces on the same mesh. The bulk term cancels exactly. -/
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
variable {d : ℕ} {μ C : ℝ} {q : Mesh 1} {V : Region}
open Five.Exterior.LimitRank Shell.LocalPhase
variable {s K B : ℝ} {S : Spectrum (rect P)} {r : ℕ}

def doubled (F : ℕ → ℝ) (n : ℕ) := exp (2*F n - F (n+n))

lemma cancel_double (q : Mesh 1) (k : ℤ) (a : 0 < n) (b : 0 < m) (c : 0 < j) :
    doubled (fun i => panel q k i m j) n =
      doubled (fun i => leafLog (beta 1 q.a) k i m j) n := by
  have h (r : ℕ) (v : 0 < r) :
      Torus.Vacuum.Forest.count (dim r m j) = (r:ℝ)*m*j :=
    dim_count ⟨r,v⟩ ⟨m,b⟩ ⟨j,c⟩
  simp only [doubled,panel,ShortTrace.normalized,leafLog,h n a,h (n+n) (by omega),Nat.cast_add]
  ring_nf

def ratioAt (k : ℤ) (q : Mesh 1) :=
  doubled (fun i => leafLog (beta 1 q.a) k i (q.sides 0).val (q.sides 1).val)
    (q.sides 2).val

lemma doubled_limit (f : Replicas.Profile k P) (p : 0 < t) (r : 0 < x) (s : 0 < y) :
    Tendsto (ratioAt k) (cutFilter x y t) (𝓝 (effective (slice P x y) t)) := by
  obtain ⟨d,g⟩ := mesh_axes (cell t x y)
  have v := tendsto_pi_nhds.mp g
  have e := panel_limit (Q:=id) (M:=fun q => (q.sides 0).val)
    (J:=fun q => (q.sides 1).val) f d r s (v 0) (v 1)
  let N := fun q : Mesh 1 => (q.sides 2).val
  have a : tracks (fun q : Mesh 1 => q.a) (cutFilter x y t) N t := v 2
  have b := ((e _ p N a).const_mul 2).sub (e _ (add_pos p p) _ (tracks_add a a))
  rw [effective,two_mul t]
  refine b.rexp.congr fun q => ?_
  exact cancel_double q k (q.sides 2).property (q.sides 0).property (q.sides 1).property

end YMCS.Marked.Stress
end
