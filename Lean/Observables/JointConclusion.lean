import JointRecovery

/-!
# Returning to the known split-band theorem after the transient
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
variable {u : ℝ}
variable {H J τ : ℝ} {A M U V : ℕ → ℝ}

theorem JointChain.individual (a : Trace F) (u : JointChain F d R b₀) :
    ∃ L b, TwoChain F d L b := by
  obtain ⟨l,h⟩ := u.sides a
  obtain ⟨N,v⟩ := eventually_atTop.mp (l.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/1024)))
  have z (n : ℕ) : side (side R N) n = side R (n+N) := by rw [side,side,side,pow_add,mul_assoc]
  refine ⟨_,fun n => sideError F d R b₀ (n+N),side_pos u.pos N,u.rank,
    (u.ceiling a _).trans (by norm_num),fun n => (h _).1,fun n => ?_,
    l.comp (tendsto_add_atTop_nat N),?_⟩
  · linarith only [v (n+N) (Nat.le_add_left N n)]
  intro n
  rw [z]
  exact (h _).2

theorem JointChain.chain (a : Trace F) (u : JointChain F d R b₀) : ∃ L b, Chain F d L b := by
  obtain ⟨_,_,t⟩ := u.individual a
  exact t.chain a

theorem JointChain.clovers (a : Candidate 1 l P) (u : JointChain (Stress.rect P) d R b₀) :
    ∃ α, Ranked l d α := by
  obtain ⟨_,_,t⟩ := u.individual (raw_trace one_pos a)
  exact t.clovers a

#print axioms JointChain.individual
#print axioms JointChain.chain
#print axioms JointChain.clovers

end YMCS.Five.Exterior.Slab.Band
