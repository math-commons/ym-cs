import TripletRaw

/-!
# Three partition functions on a common cutoff at just one physical scale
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

def Pass (g : ℝ) (k : ℤ) (S L : ℝ) (r j : ℕ) :=
  ∃ᶠ o in base S L, short g k j o ≤ cap r ∧ reading g k j o ≤ cap r

theorem Pass.two (h : Pass g k S L r j) (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (u : 0 < L) : Two (box P L) r (ratio j) :=
  ⟨le_of_tendsto_of_frequently (short_limit p a s u j) (h.mono fun _ e => e.1),
    le_of_tendsto_of_frequently (long_limit p a s u j) (h.mono fun _ e => e.2)⟩

theorem Budget.stable (b : Budget r (ratio j) τ N) (p : 0 < g) (a : Candidate g k P)
    (s : 0 < S) (q : 0 < r) (u : 0 < L) (h : Pass g k S L r j) :
    Stable (Stress.rect P) r :=
  b.certify p a u q (h.two p a s u)

theorem eventually_pass (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (v : Stable (Stress.rect P) r) (j : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ o in base S L, short g k j o < cap r ∧ reading g k j o < cap r := by
  filter_upwards [late (show 1 ≤ ratio j by linarith only [tall j]) v,eventually_gt_atTop 0]
    with L h u
  exact ((short_limit p a s u j).eventually (gt_mem_nhds h.1)).and
    ((long_limit p a s u j).eventually (gt_mem_nhds h.2))

theorem pass_of_rank (p : 0 < g) (a : Candidate g k P) (s : 0 < S)
    (v : Stable (Stress.rect P) r) (j : ℕ) : ∀ᶠ L in atTop, Pass g k S L r j := by
  filter_upwards [eventually_pass p a s v j,eventually_gt_atTop 0] with L h u
  haveI := base_live s u
  exact (h.mono fun _ y => And.intro (le_of_lt y.1) (le_of_lt y.2)).frequently

theorem Budget.iff_rank (b : Budget r (ratio j) τ N) (p : 0 < g) (a : Candidate g k P)
    (s : 0 < S) (q : 0 < r) :
    (∃ L, 0 < L ∧ Pass g k S L r j) ↔ Stable (Stress.rect P) r := by
  refine ⟨fun ⟨_,u,h⟩ => b.stable p a s q u h,fun v => ?_⟩
  exact ((eventually_gt_atTop 0).and (pass_of_rank p a s v j)).exists

#print axioms Pass.two
#print axioms Budget.stable
#print axioms eventually_pass
#print axioms pass_of_rank
#print axioms Budget.iff_rank

end YMCS.Five.Exterior.Slab.AlongTime.Window
