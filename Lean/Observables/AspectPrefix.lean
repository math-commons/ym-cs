import AspectTower

/-!
# A single scalar bound over finite prefixes of the signed partition functions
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

lemma relative_measure (P : Period → ℝ) (S R : ℝ) (n : ℕ) :
    measure (relative P S) R n = measure P R n := by
  simp only [measure,run,Stress.rect,relative,slide,period_next,later]
  simp [ObservationGrid.cell,massVol]
  ring

theorem sample_limit (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (u : 0 < R) (n : ℕ) :
    Tendsto (sample g k n) (base S R) (𝓝 (measure P R n)) := by
  have b := (((run_limit p a s u n).const_mul 54).sub (run_limit p a s u (n+1))).div_const 53
  rw [← relative_measure P S]
  exact b.congr fun o => (exact_sample p k n o).symm

def total (g : ℝ) (k : ℤ) (m : ℕ) (o : Mesh S) :=
  ∑ i ∈ range m, sample g k i o / ratio i

theorem total_limit (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (u : 0 < R) (m : ℕ) :
    Tendsto (total g k m) (base S R) (𝓝 (∑ i ∈ range m, measure P R i / ratio i)) :=
  tendsto_finsetSum _ fun i _ => (sample_limit p a s u i).div_const _

def Prefix (g : ℝ) (k : ℤ) (S R : ℝ) :=
  ∃ C : ℝ, ∀ m, ∃ᶠ o in base S R, total g k m o ≤ C

theorem prefix_iff (p : 0 < g) (a : Candidate g k P) (s : 0 < S) (u : 0 < R) :
    Prefix g k S R ↔ StableRank P := by
  rw [← consecutive_iff p a u,reduced_sum P u]
  have r (i : ℕ) := div_nonneg (measure_nn (Band.raw_trace p a) u i) (ratio_pos i).le
  constructor
  · rintro ⟨C,b⟩
    exact summable_of_sum_range_le r fun m =>
      le_of_tendsto_of_frequently (total_limit p a s u m) (b m)
  intro w
  haveI := base_live s u
  refine ⟨(∑' i, measure P R i / ratio i) + 1,fun m => ?_⟩
  have e := (w.sum_le_tsum (range m) (fun i _ => r i)).trans_lt (lt_add_one _)
  exact (((total_limit p a s u m).eventually (gt_mem_nhds e)).mono
    fun _ h => le_of_lt h).frequently

#print axioms relative_measure
#print axioms sample_limit
#print axioms total_limit
#print axioms prefix_iff

end YMCS.Five.Exterior.Slab.AlongTime
