import AspectPrefix

/-!
# Fixed tolerance, with no convergence rate or assumed thermal multiplicity
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

def Screen (g : ℝ) (k : ℤ) (S R B : ℝ) :=
  ∀ᶠ n in atTop, ∃ᶠ o in base S R, sample g k n o ≤ B

lemma Screen.chain (h : Screen g k S R B) (p : 0 < g) (a : Candidate g k P)
    (s : 0 < S) (u : 0 < R) : consecutive P R := by
  refine consecutive_of_bound (Band.raw_trace p a) u (B:=B) ?_
  exact h.mono fun i y => le_of_tendsto_of_frequently (sample_limit p a s u i) y

theorem Screen.identify (h : Screen g k S R B) (p : 0 < g) (a : Candidate g k P)
    (s : 0 < S) (u : 0 < R) :
    ∃ z d, 0 < (d:ℕ) ∧ Uniform (Stress.rect P) z (log d) ∧ log d ≤ B ∧
      Tendsto (measure P R) atTop (𝓝 (log d)) := by
  obtain ⟨z,d,q,v,t⟩ := (h.chain p a s u).identify p a u
  exact ⟨z,d,q,v,le_of_tendsto t (h.mono fun i y => le_of_tendsto_of_frequently
    (sample_limit p a s u i) y),t⟩

lemma screen_of_rank (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (u : 0 < R)
    (q : 0 < d) (v : Uniform (Stress.rect P) z (log d)) (b : log d < B) :
    Screen g k S R B := by
  haveI := base_live s u
  filter_upwards [(measure_limit (Band.raw_trace p a) q v u).eventually (gt_mem_nhds b)]
    with i y
  exact (((sample_limit p a s u i).eventually (gt_mem_nhds y)).mono
    fun _ w => le_of_lt w).frequently

theorem screen_iff (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (u : 0 < R) :
    (∃ B, Screen g k S R B) ↔ StableRank P := by
  constructor
  · rintro ⟨_,h⟩
    exact (consecutive_iff p a u).mp (h.chain p a s u)
  rintro ⟨_,_,q,v⟩
  exact ⟨_,screen_of_rank p a s u q v (lt_add_one _)⟩

theorem Screen.clovers (h : Screen 1 l S R B) (s : 0 < S) (u : 0 < R) :
    ∃ d α, Ranked l d α ∧ log d ≤ B := by
  obtain ⟨P,a,_⟩ := Descent.common_profile (l:ℤ) one_pos
  obtain ⟨_,d,q,v,b,_⟩ := h.identify one_pos a s u
  obtain ⟨α,c⟩ := clover_rank a q v
  exact ⟨d,α,c,b⟩

#print axioms Screen.chain
#print axioms Screen.identify
#print axioms screen_of_rank
#print axioms screen_iff
#print axioms Screen.clovers

end YMCS.Five.Exterior.Slab.AlongTime
