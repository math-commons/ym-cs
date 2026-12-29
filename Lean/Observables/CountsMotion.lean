import CountsSeed

/-!
# Pass the finitely many readings through arbitrary moving meshes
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

lemma reading_limit (f : Replicas.Profile k P) (u : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (a : 0 < L) (b : 0 < V) (c : 0 < W)
    (t : Stress.tracks (fun i => (G i).a) φ N L)
    (x : Stress.tracks (fun i => (G i).a) φ H V)
    (y : Stress.tracks (fun i => (G i).a) φ J W) (z : ℝ) (g : 0 < m) :
    Tendsto (fun i => reading (G i) k z (N i) (H i) (J i) m) φ
      (𝓝 (exp (Stress.rect P (m*L) V W - z*(m*L*V*W)))) := by
  have h := Stress.panel_limit f u b c x y
  have v := h _ (show 0 < (m:ℝ)*L by positivity) (fun i => m*N i)
    (by simpa only [mul_comm m] using Stress.tracks_mul t m)
  unfold Stress.tracks at t x y
  rw [show z*(m*L*V*W) = m*(z*(L*V*W)) by ring]
  exact (v.sub (((t.mul x).mul y).const_mul z |>.const_mul (m:ℝ))).rexp

def Accurate (P : Period → ℝ) (d : ℕ) (L ε z : ℝ) :=
  0 < L ∧ ∀ V ∈ Set.Icc L ((2*size d:ℕ)*L), ∀ W ∈ Set.Icc L ((2*size d:ℕ)*L),
    ∀ m : ℕ, 0 < m → m ≤ d+1 →
      |exp (Stress.rect P (m*L) V W - z*(m*L*V*W)) - (d:ℝ)| < ε

theorem Accurate.read (h : Accurate P d L ε z) (f : Replicas.Profile k P)
    (u : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (v : V ∈ Set.Icc L ((2*size d:ℕ)*L)) (w : W ∈ Set.Icc L ((2*size d:ℕ)*L))
    (t : Stress.tracks (fun i => (G i).a) φ N L)
    (x : Stress.tracks (fun i => (G i).a) φ H V)
    (y : Stress.tracks (fun i => (G i).a) φ J W) :
    ∀ᶠ i in φ, ∀ m : ℕ, 0 < m → m ≤ d+1 →
      |reading (G i) k z (N i) (H i) (J i) m - (d:ℝ)| ≤ ε := by
  have e : ∀ᶠ i in φ, ∀ m ∈ Set.Icc 1 (d+1),
      |reading (G i) k z (N i) (H i) (J i) m - (d:ℝ)| ≤ ε := by
    apply (eventually_all_finite (Set.finite_Icc _ _)).mpr
    intro m hm
    have j := reading_limit f u h.1 (h.1.trans_le v.1) (h.1.trans_le w.1) t x y z hm.1
    exact (j.sub_const (d:ℝ)).abs.eventually_le_const (h.2 _ v _ w _ hm.1 hm.2)
  exact e.mono fun _ p m a b => p m ⟨a,b⟩

#print axioms reading_limit
#print axioms Accurate.read

end YMCS.Five.Exterior.Counts
