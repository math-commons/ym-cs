import GroundWindowReturn

/-!
# One cube and the top transfer weights at two spatial squares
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
variable {H : ℝ} {W : Spectrum (Stress.rect Q)} {o : Mesh S}

def bareTicket (k : ℤ) (K : ℝ) (o : Mesh 1) :=
  initial k o + coefficient K * groundCost k o

def Near (k : ℤ) (r : ℕ) (K L : ℝ) :=
  ∃ᶠ o in base 1 L, bareTicket k K o ≤ cap r

theorem bare_limit (a : Candidate 1 k P) (V : Spectrum (Stress.rect P))
    (K : ℝ) (u : 0 < L) : Tendsto (bareTicket k K) (base 1 L) (𝓝 (ticket V K L)) := by
  obtain ⟨b,f⟩ := Stress.relative_data a
  obtain ⟨W⟩ := spectra b.trace
  have w := ground_cost_limit f W u 0
  rw [show length L 0 = L by simp [length]] at w
  rw [← ticket_shift V (z:= -(P (refPeriod 1)/1^3)) W K u]
  exact (initial_converges f W u).add (w.const_mul (coefficient K))

theorem late_ticket (a : Candidate 1 k P) (K : ℝ) (v : Stable (Stress.rect P) r) :
    ∀ᶠ L in atTop, ∀ᶠ o in base 1 L, bareTicket k K o < cap r := by
  obtain ⟨z,d,q,h,w⟩ := v
  obtain ⟨V⟩ := spectra (Band.raw_trace one_pos a)
  filter_upwards [eventually_gt_atTop 0,
    (ticket_limit V K q w).eventually (gt_mem_nhds (log_under q h))] with L p y
  exact (bare_limit a V K p).eventually (gt_mem_nhds y)

theorem Budget.bare_iff (b : Budget r K τ N) (a : Candidate 1 k P) (q : 0 < r) :
    (∃ L, 0 < L ∧ Near k r K L) ↔ Stable (Stress.rect P) r := by
  obtain ⟨V⟩ := spectra (Band.raw_trace one_pos a)
  refine ⟨fun ⟨_,p,h⟩ => b.ground one_pos a V p q
    (le_of_tendsto_of_frequently (bare_limit a V K p) h),fun v => ?_⟩
  obtain ⟨L,u,m⟩ := ((eventually_gt_atTop 0).and (late_ticket a K v)).exists
  haveI := base_live one_pos u
  exact ⟨L,u,(m.mono fun _ f => f.le).frequently⟩

theorem cube_and_tops (q : 0 < r) :
    ∀ᶠ j in atTop, ∀ l : ℕ, (∃ L, 0 < L ∧ Near l r (ratio j) L) ↔ ThermalBound.Scalar l r := by
  obtain ⟨_,_,v⟩ := budgets r
  filter_upwards [v] with i b l
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  exact (b.bare_iff a q).trans (standard_iff a)

#print axioms bare_limit
#print axioms late_ticket
#print axioms Budget.bare_iff
#print axioms cube_and_tops

end YMCS.Five.Exterior.Slab.AlongTime.Window
