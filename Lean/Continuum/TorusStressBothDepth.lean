import TorusStressTwinLimit
/-! Both doubled-time grids reach arbitrary depth and have nonzero signed mass. -/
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

def atDepth (o : ℕ+) (τ θ : ℝ) (q : Mesh 1) (n m j : ℕ) :=
  countDepth o τ o.val θ (patch q n m j)

lemma twin_depth (p : 0 < τ) (u : 1 < o.val) (a : 0 < θ) (b : θ < 1)
    (i : 0 < t) (r : 0 < x) (s : 0 < y) (L : Period) :
    Tendsto (fun q => atDepth o τ θ q (countAt o θ t q + countAt o θ t q)
      (countAt o θ x q) (countAt o θ y q)) (approach thermalNode L) atTop := by
  have v := count_tracks u a b i L
  exact deep_patch (Q:=id) p u a b (mesh_axes L).1 (add_pos i i) r s
    (tracks_add v v) (count_tracks u a b r L) (count_tracks u a b s L)
    (.of_forall fun q => ⟨dvd_add (count_dvd o θ t q)
      (count_dvd o θ t q),count_dvd o θ x q,count_dvd o θ y q⟩)

lemma base_depth (p : 0 < τ) (u : 1 < o.val) (a : 0 < θ) (b : θ < 1)
    (i : 0 < t) (r : 0 < x) (s : 0 < y) (L : Period) :
    Tendsto (fun q => atDepth o τ θ q (countAt o θ t q)
      (countAt o θ x q) (countAt o θ y q)) (approach thermalNode L) atTop :=
  deep_patch (Q:=id) p u a b (mesh_axes L).1 i r s
    (count_tracks u a b i L) (count_tracks u a b r L) (count_tracks u a b s L)
    (.of_forall fun q => ⟨count_dvd o θ t q,count_dvd o θ x q,count_dvd o θ y q⟩)

def comparison (k : ℤ) (R : Selection) (r : ℕ) (q : Mesh 1) (n m j : ℕ) :=
  retainedSize k R q n m j ^ 2 ≤ ((r:ℝ)+1/16)*retainedSize k R q (n+n) m j

lemma comparison_at (k : ℤ) (p : 0 < τ) (u : 1 < o.val) (a : 0 < θ) (b : θ < 1)
    (i : 0 < t) (e : 0 < x) (s : 0 < y) (L : Period) (r : ℕ) :
    ∀ᶠ q in approach thermalNode L,
      comparison k (activeRoute o p o.val θ) r q
        (countAt o θ t q) (countAt o θ x q) (countAt o θ y q) ↔
      alignedTwin k o p θ t x y q ≤ (r:ℝ)+1/16 := by
  have v := count_tracks u a b i L
  filter_upwards [positive_size (Q:=id) (active_reliable k p u a o) (mesh_axes L).1
    (add_pos i i) e s (tracks_add v v) (count_tracks u a b e L)
    (count_tracks u a b s L)] with q h
  exact (div_le_iff₀ h).symm

end YMCS.Marked.Stress
end
