import StairPolynomial

/-!
# The polynomial bound applies to the continuum, signed ground and trial tests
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

variable {M i j₀ : ℕ} {e h D α₀ β ρ : ℝ}

theorem Shorter.ground (b : Shorter r K τ M) (q : 0 < r) (p : 0 < g) (a : Candidate g k P)
    (V : Spectrum (Stress.rect P)) (u : 0 < L) (w : ticket V K L ≤ cap r) :
    Stable (Stress.rect P) r := by
  have y := ticket_two V u (by linarith only [b.wide]) w
  exact b.stable q p a u le_rfl y.1 y.2

theorem Shorter.trial_iff (b : Shorter r K τ M) (q : 0 < r) (p : 0 < g)
    (a : Candidate g k P) (t : TrueLimit g k P) :
    (∃ L, 0 < L ∧ Reach g k r K L) ↔ Stable (Stress.rect P) r := by
  obtain ⟨V⟩ := spectra (Band.raw_trace p a)
  refine ⟨?_,fun v => ?_⟩
  · rintro ⟨L,u,h⟩
    exact b.ground q p a V u (h.bound p a t V u (by linarith only [b.wide]))
  obtain ⟨L,u,v⟩ := ((eventually_gt_atTop 0).and (late_force p a t K v)).exists
  exact ⟨L,u,v.reach p u⟩

theorem Shorter.bare_iff (b : Shorter r K τ M) (q : 0 < r) (a : Candidate 1 k P) :
    (∃ L, 0 < L ∧ Near k r K L) ↔ Stable (Stress.rect P) r := by
  obtain ⟨V⟩ := spectra (Band.raw_trace one_pos a)
  refine ⟨fun ⟨_,p,h⟩ => b.ground q one_pos a V p
    (le_of_tendsto_of_frequently (bare_limit a V K p) h),fun v => ?_⟩
  obtain ⟨L,u,m⟩ := ((eventually_gt_atTop 0).and (late_ticket a K v)).exists
  haveI := base_live one_pos u
  exact ⟨L,u,(m.mono fun _ f => f.le).frequently⟩

theorem Shorter.pass_iff (b : Shorter r (ratio j) τ M) (q : 0 < r)
    (p : 0 < g) (a : Candidate g k P) (s : 0 < S) :
    (∃ L, 0 < L ∧ Pass g k S L r j) ↔ Stable (Stress.rect P) r := by
  refine ⟨fun ⟨_,u,h⟩ => ?_,fun v => ?_⟩
  · have t := h.two p a s u
    exact b.stable q p a u le_rfl t.1 t.2
  exact ((eventually_gt_atTop 0).and (pass_of_rank p a s v j)).exists

#print axioms Shorter.ground
#print axioms Shorter.trial_iff
#print axioms Shorter.bare_iff
#print axioms Shorter.pass_iff

end YMCS.Five.Exterior.Slab.AlongTime.Window
