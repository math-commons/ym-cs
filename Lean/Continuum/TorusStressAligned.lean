import TorusStressPhysical
import TorusStressKept
/-! Round lengths in units of the current block. Even an unaligned input mesh now generates divisible test rectangles. -/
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
open Shell.Unpaired Shell.MarkFlow
open Real

def blockSize (o : ℕ+) (θ : ℝ) (q : Mesh 1) := q.a * radixStep o.val θ q

def countAt (o : ℕ+) (θ t : ℝ) (q : Mesh 1) :=
  radixStep o.val θ q * ticks (blockSize o θ) t q

lemma count_dvd (o : ℕ+) (θ t : ℝ) (q : Mesh 1) :
    radixStep o.val θ q ∣ countAt o θ t q := dvd_mul_right _ _

lemma count_tracks (u : 1 < o.val) (a : 0 < θ) (b : θ < 1) (p : 0 < t) (L : Period) :
    tracks (fun q : Mesh 1 => q.a) (approach thermalNode L) (countAt o θ t) t := by
  have v (q : Mesh 1) : 0 < blockSize o θ q :=
    mul_pos q.pos (by exact_mod_cast radix_pos u θ q)
  have d : Tendsto (blockSize o θ) (approach thermalNode L) (𝓝 0) :=
    (radix_small u a.le b L).2
  have h : Tendsto (fun q => blockSize o θ q * ticks (blockSize o θ) t q)
      (approach thermalNode L) (𝓝 t) := ticks_limit v d p
  exact h.congr fun q => by rw [countAt,Nat.cast_mul,blockSize,mul_assoc]

def alignedSignal (k : ℤ) (o : ℕ+) (p : 0 < τ) (θ t x y : ℝ) (q : Mesh 1) :=
  keptSignal q k (activeRoute o p o.val θ) (countAt o θ t q) (countAt o θ 1 q)
    (countAt o θ x q) (countAt o θ y q)

theorem aligned_limit (f : Replicas.Profile k P) (p : 0 < τ) (u : 1 < o.val)
    (a : 0 < θ) (b : θ < 1) (i : 0 < t) (r : 0 < x) (s : 0 < y) (L : Period) :
    Tendsto (alignedSignal k o p θ t x y) (approach thermalNode L)
      (𝓝 (contrast (fun z => rect P z x y) t)) :=
  kept_limit (Q:=id) f (active_reliable k p u a o) (mesh_axes L).1 i r s
    (count_tracks u a b i L) (count_tracks u a b r L) (count_tracks u a b s L)
    (count_tracks u a b one_pos L)

end YMCS.Marked.Stress
end
