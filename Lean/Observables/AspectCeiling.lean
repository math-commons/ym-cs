import AspectConverge

/-!
# Any finite ceiling suffices, and the asymptotic ceiling determines the rank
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

def Ceiling (g : ℝ) (k : ℤ) (S R B : ℝ) :=
  ∀ᶠ n in atTop, ∃ᶠ o in base S (length R n), reading g k n o ≤ B

lemma Ceiling.prices (h : Ceiling g k S R B) (p : 0 < g) (a : Candidate g k P)
    (s : 0 < S) (u : 0 < R) : series P R :=
  series_of_bounded u p a (h.mono fun n e => le_of_tendsto_of_frequently
    (reading_limit p a s u n) e)

theorem Ceiling.identify (h : Ceiling g k S R B) (p : 0 < g) (a : Candidate g k P)
    (s : 0 < S) (u : 0 < R) :
    ∃ z d, 0 < (d:ℕ) ∧ Uniform (Stress.rect P) z (log d) ∧ log d ≤ B ∧
      Tendsto (fun n => ratio n * bill P R n) atTop (𝓝 (log d)) := by
  obtain ⟨z,d,q,v⟩ := (h.prices p a s u).rank p a u
  have t := read_rank (Band.raw_trace p a) q v u
  exact ⟨z,d,q,v,le_of_tendsto t (h.mono fun n e => le_of_tendsto_of_frequently
    (reading_limit p a s u n) e),t⟩

lemma ceiling_of_rank (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (u : 0 < R)
    (q : 0 < d) (v : Uniform (Stress.rect P) z (log d)) (b : log d < B) :
    Ceiling g k S R B := by
  filter_upwards [(read_rank (Band.raw_trace p a) q v u).eventually (gt_mem_nhds b)] with n y
  haveI := base_live s (long u n)
  exact (((reading_limit p a s u n).eventually (gt_mem_nhds y)).mono
    fun _ i => le_of_lt i).frequently

theorem ceiling_iff (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (u : 0 < R) :
    (∃ B, Ceiling g k S R B) ↔ StableRank P := by
  constructor
  · rintro ⟨_,h⟩
    exact (h.prices p a s u).rank p a u
  rintro ⟨_,_,q,v⟩
  exact ⟨_,ceiling_of_rank p a s u q v (lt_add_one _)⟩

#print axioms Ceiling.prices
#print axioms Ceiling.identify
#print axioms ceiling_of_rank
#print axioms ceiling_iff

end YMCS.Five.Exterior.Slab.AlongTime
