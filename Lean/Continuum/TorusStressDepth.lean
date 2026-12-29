import TorusStressAligned
/-! All three partition readings in the excitation diagnostic have diverging depth on unrestricted mesh approaches. -/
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

def timeCount (o : ℕ+) (θ t : ℝ) (n : ℕ) (q : Mesh 1) :=
  countAt o θ t q + n * countAt o θ 1 q

lemma time_tracks (u : 1 < o.val) (a : 0 < θ) (b : θ < 1) (p : 0 < t)
    (n : ℕ) (L : Period) :
    tracks (fun q : Mesh 1 => q.a) (approach thermalNode L) (timeCount o θ t n) (t+n) := by
  have v := count_tracks u a b one_pos L
  have r := (count_tracks u a b p L).add (v.const_mul (n:ℝ))
  rw [mul_one] at r
  refine r.congr fun q => ?_
  simp only [timeCount,Nat.cast_add,Nat.cast_mul]
  ring

def signalDepth (o : ℕ+) (τ θ t x y : ℝ) (n : ℕ) (q : Mesh 1) :=
  countDepth o τ o.val θ (patch q (timeCount o θ t n q) (countAt o θ x q) (countAt o θ y q))

theorem signal_depth (p : 0 < τ) (u : 1 < o.val) (a : 0 < θ) (b : θ < 1)
    (i : 0 < t) (r : 0 < x) (s : 0 < y) (n : ℕ) (L : Period) :
    Tendsto (signalDepth o τ θ t x y n) (approach thermalNode L) atTop := by
  exact deep_patch (Q:=id) p u a b (mesh_axes L).1 (show (0:ℝ)<t+n by positivity) r s
    (time_tracks u a b i n L) (count_tracks u a b r L) (count_tracks u a b s L)
    (.of_forall fun q => ⟨dvd_add (count_dvd o θ t q)
      (dvd_mul_of_dvd_right (count_dvd o θ 1 q) n),count_dvd o θ x q,count_dvd o θ y q⟩)

end YMCS.Marked.Stress
end
