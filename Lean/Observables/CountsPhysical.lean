import CountsRestart

/-!
# Transfer gap on all large lattice rectangles from the continuum thermal rank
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

theorem restart (f : Replicas.Profile k P) (p : 0 < d)
    (h : Fast (Stress.rect P) z d (pref d) μ) (g : 0 < σ) (q : d*σ < μ) :
    ∀ᶠ L in atTop, Start k d σ L := by
  filter_upwards [eventually_gt_atTop 0,h ((2*size d:ℕ):ℝ),
    slack p g q (2*pref d)] with L a e b
  have j := pref_pos d
  refine ⟨p,g,P,z,2*pref d*exp (-μ*L),f,⟨a,?_⟩,by positivity,b⟩
  intro V v W w m i u
  have r : (m:ℝ)*L ∈ Set.Icc L ((2*size d:ℕ)*L) := by
    refine ⟨le_mul_of_one_le_left a.le (by exact_mod_cast i),mul_le_mul_of_nonneg_right ?_ a.le⟩
    exact_mod_cast (u.trans (size_hi d)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  apply lt_of_le_of_lt (e _ r _ v _ w)
  exact mul_lt_mul_of_pos_right (by linarith only [j]) (exp_pos _)

theorem physical (p : ThermalBound.Scalar l r) :
    ∃ d σ, 0 < d ∧ d ≤ r ∧ 0 < σ ∧ ∀ᶠ L in atTop, Start l d σ L := by
  obtain ⟨P,z,d,μ,f,a,b,c,h⟩ := p
  have v : 0 < (d:ℝ) := by exact_mod_cast a
  have g : 0 < μ/2/(d:ℝ) := by positivity
  exact ⟨d,_,a,b,g,restart f a h g (by
    rw [mul_div_cancel₀ _ v.ne']; exact half_lt_self c)⟩

theorem Start.gap (h : Start k d σ L) (u : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (t : Stress.tracks (fun i => (G i).a) φ N L) :
    ∀ᶠ i in φ, ∀ x y, N i ≤ x → N i ≤ y → ∀ j, d ≤ j →
      unitWeight (bareList k (beta 1 (G i).a) x y) j ≤ exp (-σ*(G i).a) := by
  filter_upwards [h.ready u t] with i g x y a b j c
  rw [neg_mul]
  exact g.gap a b c

#print axioms restart
#print axioms physical
#print axioms Start.gap

end YMCS.Five.Exterior.Counts
