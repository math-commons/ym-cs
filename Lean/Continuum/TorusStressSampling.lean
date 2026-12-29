import TorusStressSubsample
import TorusStressTotal
/-! The cutoff time count can move. Every integer multiple of the same count samples the corresponding continuum moment. -/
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

lemma tracks_mul (a : tracks A l N t) (r : ℕ) :
    tracks A l (fun i => N i*r) (r*t) :=
  ((show Tendsto (fun i => A i * N i) l (𝓝 t) from a).const_mul (r:ℝ)).congr
    fun i => by rw [Nat.cast_mul]; ring

lemma moment_mesh (b : movingLimit A l B f) (p : 0 < t) (a : tracks A l N t)
    (r : ℕ) (g : 0 < r) :
    Tendsto (fun i => exp (B i (N i*r))) l (𝓝 (exp (f (r*t)))) :=
  (b _ (mul_pos (by exact_mod_cast g) p) _ (tracks_mul a r)).rexp

theorem power_motion (d : Tendsto A l (𝓝 0)) (b : movingLimit A l B f)
    (e : ∀ i, TwoStep (B i) (Y i)) (h : HeatList f X)
    (p : 0 < t) (a : tracks A l N t) :
    Moves l (fun i => sampledPower (Y i) (N i))
      (fun i r => exp (B i (N i*r))) (atTime X t) (fun r => exp (f (r*t))) :=
  ⟨integer_list (heat_scale h p),(many d a p 2).mono fun i r => (e i).sampled r,
    moment_mesh b p a⟩

end YMCS.Marked.Stress
end
