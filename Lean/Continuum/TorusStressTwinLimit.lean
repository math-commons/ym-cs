import TorusStressTwins
/-! The doubled comparison converges with arbitrary moving transverse and time counts. -/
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
variable {Q : ι → Mesh 1} {N M J : ι → ℕ}
variable {n m j : ℕ}
open Shell Shell.LocalPhase
variable {R : Selection} {o : ℕ+} {θ τ : ℝ}
open Shell.Unpaired Shell.MarkFlow
open Real

open Five.Exterior Five.Exterior.LimitRank
variable {B H K T : ℝ} {r : ℕ}

def twin (k : ℤ) (R : Selection) (q : Mesh 1) (n m j : ℕ) :=
  retainedSize k R q n m j ^ 2 / retainedSize k R q (n+n) m j

lemma twin_limit (f : Replicas.Profile k P) (w : Reliable k R)
    (d : Tendsto (fun i => (Q i).a) l (𝓝 0)) (p : 0 < t) (u : 0 < x) (v : 0 < y)
    (a : tracks (fun i => (Q i).a) l N t)
    (b : tracks (fun i => (Q i).a) l M x)
    (c : tracks (fun i => (Q i).a) l J y) :
    Tendsto (fun i => twin k R (Q i) (N i) (M i) (J i)) l (𝓝 (effective (slice P x y) t)) := by
  have h := retained_limit (Q:=Q) f w d u v b c
  have e := ((h _ p N a).const_mul 2).sub (h _ (add_pos p p) _ (tracks_add a a))
  rw [effective,two_mul t]
  refine e.rexp.congr' ?_
  filter_upwards [positive_size (Q:=Q) w d p u v a b c,
    positive_size (Q:=Q) w d (add_pos p p) u v (tracks_add a a) b c] with i l₁ l₂
  exact paired_cancel (Q i) k R _ _ _ l₁ l₂

def alignedTwin (k : ℤ) (o : ℕ+) (p : 0 < τ) (θ t x y : ℝ) (q : Mesh 1) :=
  twin k (activeRoute o p o.val θ) q (countAt o θ t q) (countAt o θ x q) (countAt o θ y q)

theorem aligned_twin_limit (f : Replicas.Profile k P) (p : 0 < τ) (u : 1 < o.val)
    (a : 0 < θ) (b : θ < 1) (i : 0 < t) (r : 0 < x) (s : 0 < y) (L : Period) :
    Tendsto (alignedTwin k o p θ t x y) (approach thermalNode L)
      (𝓝 (effective (slice P x y) t)) :=
  twin_limit (Q:=id) f (active_reliable k p u a o) (mesh_axes L).1 i r s
    (count_tracks u a b i L) (count_tracks u a b r L) (count_tracks u a b s L)

end YMCS.Marked.Stress
end
