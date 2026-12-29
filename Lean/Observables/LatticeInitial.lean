import LatticeRates

/-!
# A rank-one continuum estimate gives small bare losses on every fine mesh
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Lattice
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K B L R C η μ S : ℝ} {k : ℤ} {l : ℕ}
variable {n j m t s x y a b c u v w i : ℕ}
variable {X D : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}
variable {U V W z : ℝ}

lemma cost_identity (q : Mesh 1) (k : ℤ) (a : 0 < t) (x y : ℕ) :
    cost (beta 1 q.a) k t x y =
      2*Stress.panel q k t x y - Stress.panel q k (2*t) x y := by
  rw [cost,Stress.panel,Stress.panel,ShortTrace.normalized,ShortTrace.normalized,
    dim_size x y a (by norm_num : 0 < 2),Nat.cast_ofNat,leafLog,leafLog]
  ring

lemma doubled (h : Stress.tracks (fun i => (G i).a) φ N L) :
    Stress.tracks (fun i => (G i).a) φ (fun i => 2*N i) (2*L) := by
  simpa only [Nat.cast_ofNat,mul_comm 2] using Stress.tracks_mul h 2

lemma cost_limit (f : Replicas.Profile k P) (u : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (a : 0 < L) (b : 0 < U) (c : 0 < V)
    (t : Stress.tracks (fun i => (G i).a) φ N L)
    (x : Stress.tracks (fun i => (G i).a) φ M U)
    (y : Stress.tracks (fun i => (G i).a) φ J V) :
    Tendsto (fun i => cost (beta 1 (G i).a) k (N i) (M i) (J i)) φ
      (𝓝 (2*Stress.rect P L U V - Stress.rect P (2*L) U V)) := by
  have h := Stress.panel_limit f u b c x y
  refine (((h _ a _ t).const_mul 2).sub (h _ (by positivity : 0 < 2*L) _
    (doubled t))).congr' ?_
  filter_upwards [Stress.many u t a 1] with i r
  exact (cost_identity _ _ r _ _).symm

def SmallStart (P : Period → ℝ) (L : ℝ) :=
  0 < L ∧ ∀ x ∈ Set.Icc L (2*L), ∀ y ∈ Set.Icc L (2*L),
    2*Stress.rect P L x y - Stress.rect P (2*L) x y < allowance 0

theorem start_late (w : Uniform (Stress.rect P) z 0) : ∀ᶠ L in atTop, SmallStart P L := by
  have e := allowance_pos 0
  filter_upwards [eventually_gt_atTop 0,w 2 (allowance 0/4) (by positivity)] with L p h
  refine ⟨p,fun x u y v => ?_⟩
  have a := (abs_lt.mp (h L ⟨le_rfl,by linarith⟩ x u y v)).2
  have b := (abs_lt.mp (h (2*L) ⟨by linarith,le_rfl⟩ x u y v)).1
  unfold LimitRank.excess at a b
  linarith only [a,b,e]

#print axioms cost_identity
#print axioms doubled
#print axioms cost_limit
#print axioms start_late

end YMCS.Five.Exterior.Slab.AlongTime.Lattice
