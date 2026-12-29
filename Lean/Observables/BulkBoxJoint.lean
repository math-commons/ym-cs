import BulkBoxFirst

/-!
# Unconditional agreement of both pressure limits and every simultaneous large-box path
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

lemma fits (h : Stress.tracks (fun i => (G i).a) J M L)
    (b : ∀ j, Tendsto (fun i => lengths (G i) j) J atTop) :
    ∀ᶠ i in J, ∀ j, M i ≤ size (G i) j := by
  refine eventually_all.mpr fun j => ?_
  have u : Tendsto (fun i => (G i).a * M i) J (𝓝 L) := h
  filter_upwards [u.eventually (gt_mem_nhds (lt_add_one _)),
    (b j).eventually (eventually_ge_atTop (L+1))] with i p q
  have y : (G i).a * M i < (G i).a * size (G i) j := p.trans_le q
  exact_mod_cast (lt_of_mul_lt_mul_left y (G i).pos.le).le

theorem joint (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (v : Tendsto (fun i => (G i).a) J (𝓝 0))
    (b : ∀ j, Tendsto (fun i => lengths (G i) j) J atTop) :
    Tendsto (fun i => observed g k (G i)) J (𝓝 (pressure (Stress.rect (relative P S)))) := by
  have t := relative_trace p a S
  apply tendsto_order.2
  constructor
  · intro B y
    filter_upwards [(lattice_first p a s v).eventually (lt_mem_nhds y)] with i e
    exact e.trans_le (wedge p k (G i) le_rfl (G i).counts).1
  intro B y
  obtain ⟨L,u,q⟩ := ((eventually_gt_atTop 0).and ((bulk t one_pos).1.eventually (gt_mem_nhds y))).exists
  have h := Stress.ticks_limit (fun i => (G i).pos) v u
  filter_upwards [(calibrated_limit p a s v u h).eventually (gt_mem_nhds q),
    Stress.many v h u 2,fits h b] with i w j c
  exact (wedge p k (G i) j c).2.trans_lt w

theorem all_orders (p : 0 < g) (k : ℤ) (s : 0 < S) :
    ∃ P : Period → ℝ, Candidate g k P ∧
      let F := Stress.rect (relative P S)
      ∀ (ι : Type) (J : Filter ι) (G : ι → Mesh S),
        Tendsto (fun i => (G i).a) J (𝓝 0) →
        Tendsto (fun i => infiniteLattice g k (G i)) J (𝓝 (pressure F)) ∧
        ((∀ j, Tendsto (fun i => lengths (G i) j) J atTop) →
          Tendsto (fun i => observed g k (G i)) J (𝓝 (pressure F))) ∧
        ∀ t x y : ι → ℝ, Tendsto t J atTop → Tendsto x J atTop → Tendsto y J atTop →
          Tendsto (fun i => dens F (t i) (x i) (y i)) J (𝓝 (pressure F)) := by
  obtain ⟨P,a,_⟩ := Descent.common_profile k p
  exact ⟨P,a,fun _ _ _ v => ⟨lattice_first p a s v,joint p a s v,
    fun _ _ _ u x y => continuum (relative_trace p a S) u x y⟩⟩

#print axioms fits
#print axioms joint
#print axioms all_orders

end YMCS.Five.Exterior.Slab.AlongTime.Pressure
