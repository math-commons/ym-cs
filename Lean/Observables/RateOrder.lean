import RateRatio

/-!
# Order across scales for each recovered transfer power
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal ComplexConjugate
namespace YMCS.Marked.Corner.Clover.Rate
open Five.Exterior.Counts.Crossover (Peer Scale bases bases_pos curve series volumeAt Least
  recover_finite monoSum monoSum_eq spectrumSet monoSum_curve multiplicity)
open InfiniteBox
open InfiniteBox.Choice (Probability mixture character)
open InfiniteBox.Selected (Model)
open InfiniteBox.Multiples (Sectors)
open Torus Torus.ShortTrace Torus.ObservationGrid
variable {l d n m k s t : ℕ} {x y z σ : ℝ} {i j : Fin m} {a b : Fin m → ℝ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G H : α → Mesh 1}
variable {L T U : α → ℕ} {S₀ : Finset ℝ} {c : ℝ → ℝ}

open Five.Exterior.Counts.Crossover (longer)
variable {f : Mesh 1 → ℝ}

variable {G₁ H₁ : α → Mesh 1} {L₁ T₁ : α → ℕ}
variable {p q : ℝ}

structure Regular (V : Ultrafilter α) (f : Mesh 1 → ℝ) (m : ℕ) : Prop where
  rows : ∀ {G : α → Mesh 1} {L}, Scale (↑V) G L → ∃ a : Fin m → ℝ, Row V G f a
  ordered : ∀ {G H : α → Mesh 1} {L T x y}, Scale (↑V) G L → Scale (↑V) H T →
    (∀ᶠ i in (V:Filter α), (H i).a = (G i).a) → Far (↑V) G H →
    Tendsto (fun i => f (G i)) (↑V) (𝓝 x) → Tendsto (fun i => f (H i)) (↑V) (𝓝 y) →
    y ≤ x

lemma Row.comparable (u : Row V G f a) (v : Row V H f b) (g : Scale (↑V) G L)
    (w : Peer (↑V) G H L z) :
    b = powered a z := tendsto_nhds_unique (v.here w.1) (u.extract g w)

theorem Regular.separate (r : Regular V f m)
    (g : Scale (↑V) G L) (w : Scale (↑V) H T)
    (e : ∀ᶠ i in (V:Filter α), (H i).a = (G i).a) (y : Far (↑V) G H)
    (u : Row V G f a) (v : Row V H f b) (j : Fin m) :
    a j = 1 ∨ b j = 0 := by
  refine u.sorted.separate v.sorted (fun p q x z => ?_) j
  have d := g.target x
  have c := w.target z
  exact r.ordered d.1 c.1 e (y.shift d c z) (u.read (g.inset x) d).2 (v.read (w.inset z) c).2

theorem Regular.le (r : Regular V f m)
    (g : Scale (↑V) G L) (w : Scale (↑V) H T)
    (e : ∀ᶠ i in (V:Filter α), (H i).a = (G i).a)
    (u : Row V G f a) (v : Row V H f b)
    (y : ∀ᶠ i in (V:Filter α), volumeAt (G i) ≤ volumeAt (H i)) (j : Fin m) : b j ≤ a j := by
  rcases cases_volume g w e with p|p|⟨_,z,x,q⟩
  · rcases r.separate g w e p u v j with p|p
    · rw [p];exact (v.sorted.unit j).2
    rw [p];exact (u.sorted.unit j).1
  · obtain ⟨_,x,t⟩ := (y.and p.less).exists
    exact (x.not_gt t).elim
  have d : 1 ≤ z := ge_of_tendsto q.2.2
    (y.mono fun _ j => (one_le_div (volume_pos _)).mpr j)
  rw [u.comparable v x q,powered]
  exact Real.rpow_le_self_of_le_one (u.sorted.unit j).1 (u.sorted.unit j).2 d

#print axioms Row.comparable
#print axioms Regular.separate
#print axioms Regular.le

end YMCS.Marked.Corner.Clover.Rate
