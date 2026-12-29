import CountsMotion

/-!
# Uniform compactness for the growing finite window of integer sizes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1}
variable {N H J : ι → ℕ} {U : Ultrafilter ι} {σ V W : ℝ}
open Torus.Bridge.Chart (dim)
open Torus.Vacuum.Forest (count)

lemma times (t : Stress.tracks (fun i => (G i).a) φ N L) (j : ℕ) :
    Stress.tracks (fun i => (G i).a) φ (fun i => j*N i) (j*L) := by
  simpa only [mul_comm j] using Stress.tracks_mul t j

theorem extract (t : Stress.tracks (fun i => (G i).a) (U:Filter ι) N L)
    (h : ∀ᶠ i in (U:Filter ι), H i ∈ Set.Icc (N i) (j*N i)) :
    ∃ V ∈ Set.Icc L (j*L), Stress.tracks (fun i => (G i).a) (U:Filter ι) H V := by
  have m := times t j
  unfold Stress.tracks at m t
  let v := fun i => (G i).a * (H i:ℝ)
  have e : ∀ᶠ i in (U:Filter ι), (G i).a * (N i:ℝ) ≤ v i ∧
      v i ≤ (G i).a * (↑(j*N i):ℝ) := by
    filter_upwards [h] with i p
    exact ⟨mul_le_mul_of_nonneg_left (Nat.cast_le.mpr p.1) (G i).pos.le,
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr p.2) (G i).pos.le⟩
  have r : Set.Icc (L-1) (j*L+1) ∈ U.map v := by
    change ∀ᶠ i in (U:Filter ι), v i ∈ Set.Icc (L-1) (j*L+1)
    filter_upwards [e,t.eventually_const_le (by linarith : L-1 < L),
      m.eventually_le_const (by linarith : (j:ℝ)*L < j*L+1)] with i p a b
    exact ⟨a.trans p.1,p.2.trans b⟩
  obtain ⟨V,_,w⟩ := isCompact_Icc.ultrafilter_le_nhds' _ r
  have a : Tendsto v (U:Filter ι) (𝓝 V) := w
  exact ⟨V,⟨le_of_tendsto_of_tendsto t a (e.mono fun _ i => i.1),
    le_of_tendsto_of_tendsto a m (e.mono fun _ i => i.2)⟩,a⟩

lemma failure {p : ι → Prop} (h : ¬ ∀ᶠ i in φ, p i) :
    ∃ U : Ultrafilter ι, (U:Filter ι) ≤ φ ∧ ∀ᶠ i in (U:Filter ι), ¬ p i := by
  have f : ∃ᶠ i in φ, ¬ p i := fun v => h (v.mono fun _ b => not_not.mp b)
  haveI := frequently_iff_neBot.mp f
  let a := φ ⊓ 𝓟 {i | ¬ p i}
  refine ⟨Ultrafilter.of a,(Ultrafilter.of_le a).trans inf_le_left,?_⟩
  exact le_principal_iff.mp ((Ultrafilter.of_le a).trans inf_le_right)

#print axioms times
#print axioms extract
#print axioms failure

end YMCS.Five.Exterior.Counts
