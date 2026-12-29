import TrialWindowTowers

/-!
# One physical scale suffices for the signed trial criterion, even with splitting
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {W : Spectrum (Stress.rect Q)} {o : Mesh S}

open scoped InnerProductSpace ComplexConjugate
open Strip.Cutoff
variable {α₀ w₀ : ℕ → ℝ} {H H' : Strip.Cutoff.Panel} {c δ : ℝ}
variable {T : Tower (spacing L) w₀ g k L 1 1} {U : Tower (spacing L) w₀ g k L 3 3}

theorem late_force (p : 0 < g) (a : Candidate g k P) (t : TrueLimit g k P)
    (K : ℝ) (h : Stable (Stress.rect P) r) : ∀ᶠ L in atTop, Force g k r K L := by
  obtain ⟨z,d,q,j,v⟩ := h
  obtain ⟨V⟩ := spectra (Band.raw_trace p a)
  filter_upwards [eventually_gt_atTop 0,(ticket_limit V K q v).eventually
    (gt_mem_nhds (log_under q j))] with L u e
  exact force_of_lt p a t V u e

theorem Budget.trial_iff (b : Budget r K τ N) (p : 0 < g) (a : Candidate g k P)
    (t : TrueLimit g k P) (q : 0 < r) :
    (∃ L, 0 < L ∧ Reach g k r K L) ↔ Stable (Stress.rect P) r := by
  obtain ⟨V⟩ := spectra (Band.raw_trace p a)
  refine ⟨?_,fun v => ?_⟩
  · rintro ⟨L,u,h⟩
    exact b.ground p a V u q (h.bound p a t V u (by linarith only [b.wide]))
  obtain ⟨L,u,v⟩ := ((eventually_gt_atTop 0).and (late_force p a t K v)).exists
  exact ⟨L,u,v.reach p u⟩

theorem trial_scalar (q : 0 < r) :
    ∀ᶠ i in atTop, ∀ l : ℕ,
      (∃ L, 0 < L ∧ Reach 1 l r (ratio i) L) ↔ ThermalBound.Scalar l r := by
  obtain ⟨_,_,v⟩ := budgets r
  filter_upwards [v] with i b l
  obtain ⟨P,a,t,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact (b.trial_iff one_pos a t q).trans (standard_iff a)

theorem Budget.trial_plane (b : Budget r K τ N) (q : 0 < r)
    (u : 0 < L) (h : Reach 1 l r K L) :
    Separated l ∧ (Survives l ↔ 0 < Elementary.score l) := by
  obtain ⟨P,a,t,_⟩ := Descent.common_profile (l:ℤ) one_pos
  have v := (standard_iff a).mp ((b.trial_iff one_pos a t q).mp ⟨L,u,h⟩)
  exact ⟨scalar_gap v,Elementary.three_iff v⟩

#print axioms late_force
#print axioms Budget.trial_iff
#print axioms trial_scalar
#print axioms Budget.trial_plane

end YMCS.Five.Exterior.Slab.AlongTime.Window
