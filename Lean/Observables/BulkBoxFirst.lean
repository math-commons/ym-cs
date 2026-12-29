import BulkBoxFinite

/-!
# Take lattice volume first and then refine along any legal reference meshes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Pressure
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {ι I : Type*} [LinearOrder I] {J : Filter ι} {v₀ : I → ℝ} {D : I → I → I → ℝ}
variable {a₀ t₀ t₁ t₂ t₃ x₀ y₀ x₁ y₁ : I}
variable {β : ℝ}

variable {q : Mesh S} {G : ι → Mesh S} {M : ι → ℕ} {α₀ : Axis}
open Torus.Bridge.Chart (dim)

def floorAt (F : Box) (R : ℝ) :=
  dens F R R R - 27/8 * (dens F R R R - dens F (3*R) (3*R) (3*R))

lemma floor_limit (h : Trace F) : Tendsto (floorAt F) atTop (𝓝 (pressure F)) := by
  have a := (bulk h one_pos).1
  have b := a.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 3))
  have u := a.sub ((a.sub b).const_mul (27/8))
  rw [sub_self,mul_zero,sub_zero] at u
  exact u

lemma relative_trace (p : 0 < g) (a : Candidate g k P) (S : ℝ) :
    Trace (Stress.rect (relative P S)) := by
  have v := actual_trace p a one_pos (-(P (refPeriod S)/S^3))
  rw [show Stress.rect (relative P S) = box (slide P (-(P (refPeriod S)/S^3))) 1 by
    funext t x y; simp [box,Stress.rect,relative]]
  exact v

lemma triple_tracks (h : Stress.tracks (fun i => (G i).a) J M L) :
    Stress.tracks (fun i => (G i).a) J (fun i => 3*M i) (3*L) := by
  simpa only [Nat.cast_ofNat,mul_comm 3] using Stress.tracks_mul h 3

lemma floor_reading (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (v : Tendsto (fun i => (G i).a) J (𝓝 0)) (u : 0 < L)
    (h : Stress.tracks (fun i => (G i).a) J M L)
    (b : B < floorAt (Stress.rect (relative P S)) L) :
    ∀ᶠ i in J, B < infiniteLattice g k (G i) := by
  have e := calibrated_limit p a s v u h
  have y := calibrated_limit p a s v (by positivity : 0 < 3*L) (triple_tracks h)
  have t := e.sub ((e.sub y).const_mul (27/8))
  filter_upwards [t.eventually (lt_mem_nhds b),Stress.many v h u 2] with i w t
  exact w.trans_le (enclosure p k (G i) t).1

theorem lattice_first (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (v : Tendsto (fun i => (G i).a) J (𝓝 0)) :
    Tendsto (fun i => infiniteLattice g k (G i)) J (𝓝 (pressure (Stress.rect (relative P S)))) := by
  have t := relative_trace p a S
  have e := fun L h => Stress.ticks_limit (fun i => (G i).pos) v (show 0 < L from h)
  apply tendsto_order.2
  constructor
  · intro B b
    obtain ⟨L,u,q⟩ := ((eventually_gt_atTop 0).and ((floor_limit t).eventually (lt_mem_nhds b))).exists
    exact floor_reading p a s v u (e L u) q
  intro B b
  obtain ⟨L,u,q⟩ := ((eventually_gt_atTop 0).and ((bulk t one_pos).1.eventually (gt_mem_nhds b))).exists
  filter_upwards [(calibrated_limit p a s v u (e L u)).eventually (gt_mem_nhds q),
    Stress.many v (e L u) u 2] with i w y
  exact (enclosure p k (G i) y).2.trans_lt w

#print axioms floor_limit
#print axioms relative_trace
#print axioms triple_tracks
#print axioms floor_reading
#print axioms lattice_first

end YMCS.Five.Exterior.Slab.AlongTime.Pressure
