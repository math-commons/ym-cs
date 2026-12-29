import LatticeInitial

/-!
# Starting the finite iteration at a fixed physical size on an arbitrary refining family
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Lattice
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K B L R C η μ S : ℝ} {k : ℤ} {l : ℕ}
variable {n j m t s x y a b c u v w i : ℕ}
variable {X D : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}
variable {U V W z : ℝ}

lemma SmallStart.low (h : SmallStart P L) (f : Replicas.Profile k P)
    (u : Tendsto (fun i => (G i).a) φ (𝓝 0)) (b : U ∈ Set.Icc L (2*L))
    (c : V ∈ Set.Icc L (2*L)) (t : Stress.tracks (fun i => (G i).a) φ N L)
    (x : Stress.tracks (fun i => (G i).a) φ M U)
    (y : Stress.tracks (fun i => (G i).a) φ J V) :
    ∀ᶠ i in φ, error (beta 1 (G i).a) k (N i) (M i) (J i) ≤ allowance 0 := by
  have m := cost_limit f u h.1 (h.1.trans_le b.1) (h.1.trans_le c.1) t x y
  filter_upwards [m.eventually (gt_mem_nhds (h.2 _ b _ c)),Stress.many u t h.1 2] with i w r
  exact (cost_bounds (Stencil.beta_pos (G i)).le r k _ _).1.trans (le_of_lt w)

theorem SmallStart.boot (h : SmallStart P L) (f : Replicas.Profile k P)
    (u : Tendsto (fun i => (G i).a) φ (𝓝 0)) (t : Stress.tracks (fun i => (G i).a) φ N L) :
    ∀ᶠ i in φ, Ready (beta 1 (G i).a) k (N i) := by
  have z : L ≤ 2*L := by linarith [h.1]
  have b : L ∈ Set.Icc L (2*L) := ⟨le_rfl,z⟩
  have c : 2*L ∈ Set.Icc L (2*L) := ⟨z,le_rfl⟩
  filter_upwards [Stress.many u t h.1 2, h.low f u b b t t t,h.low f u b c t t (doubled t),
    h.low f u c b t (doubled t) t,h.low f u c c t (doubled t) (doubled t)] with i r a d e g
  refine ⟨(Stencil.beta_pos (G i)).le,r,?_⟩
  rintro x (rfl|rfl) y (rfl|rfl) <;> assumption

theorem bootstrap (s : ThermalBound.Scalar l 1) :
    ∃ P, Replicas.Profile l P ∧ ∀ᶠ L in atTop, SmallStart P L := by
  obtain ⟨P,z,d,μ,f,q,j,p,w⟩ := s
  have v := Cylinder.uniform_log w q p
  rw [show d=1 by omega,Nat.cast_one,log_one] at v
  exact ⟨P,f,start_late v⟩

#print axioms SmallStart.low
#print axioms SmallStart.boot
#print axioms bootstrap

end YMCS.Five.Exterior.Slab.AlongTime.Lattice
