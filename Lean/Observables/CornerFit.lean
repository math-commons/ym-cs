import CornerSeparate

/-!
# One reference cube on a simultaneous cutoff and volume schedule
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Corner.Clover
open Torus Torus.Bridge Torus.Rigid
open Chart Half Reversal
open InfiniteBox InfiniteBox.Discrete
variable {N : Shape} {d e o i j : Axis} {x : Chart.Index} {r s n m l : ℕ}
variable {P : Pattern m} {U V : Input} {f g : Input → ℂ}
variable {w : Mesh 1} {L : Axis → ℕ}

variable {I J : Type} [Fintype I] [Fintype J]
variable {α : Type*} {φ : Filter α} {G : α → Mesh 1} {H : ℝ}
variable {B : Batch I} {X : B.Sites}

variable {Y : α → B.Sites} {D : Period} {a : Plan m} {b : Plan n}
open ThermalBound (Scalar)
open Five.Exterior.Counts (Start)

def Growing (φ : Filter α) (G : α → Mesh 1) :=
  Tendsto (fun i => (G i).a) φ (𝓝 0) ∧ Escape φ (fun i => lengths (G i))

lemma Growing.fit (h : Growing φ G) (p : 0 < H) :
    ∀ᶠ u in φ, ∀ d, lengthOf (Discrete.initial G H u) ≤ number (G u) d := by
  filter_upwards [fits_late h.2 h.1 p 0] with u a
  simpa only [scale_eq,pow_zero,one_mul,Five.Exterior.Counts.length_eq] using a

lemma Batch.Follows.room (h : B.Follows φ G Y) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (p : 0 < H) (b : ∀ i, Inside (B.plan i) (fun _ => H)) :
    ∀ᶠ u in φ, B.Room (Y u) (Discrete.initial G H u) := by
  unfold Room
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  obtain ⟨a,c⟩ := (b i).2.2 j k
  have t := h i j k
  have q := t.add (v.mul_const 2)
  have e := v.mul_const 2
  rw [zero_mul,add_zero] at q
  rw [zero_mul] at e
  have y : Tendsto (fun u => (G u).a*(Discrete.initial G H u:ℝ)) φ (𝓝 (H/2)) :=
    half_tracks v p
  filter_upwards [e.eventually_lt t a,q.eventually_lt y c] with u z o
  rw [← mul_add] at o
  exact ⟨by exact_mod_cast ((mul_lt_mul_iff_right₀ (G u).pos).mp z).le,
    by exact_mod_cast (mul_lt_mul_iff_right₀ (G u).pos).mp o⟩

lemma Batch.Positive.inside (h : B.Positive) :
    ∀ᶠ L : ℝ in atTop, ∀ i, Inside (B.plan i) (fun _ => L) :=
  eventually_all.mpr fun i => inside_late ⟨h.1 i,fun j k => h.2 k i j⟩

theorem Batch.Follows.control {z : ℕ} {M : ℝ}
    (h : B.Follows φ G Y) (g : Growing φ G) (a : Start l z M H)
    (b : ∀ i, Inside (B.plan i) (fun _ => H)) :
    ∀ᶠ u in φ, ‖B.lattice (Y u) (G u) l‖^8 ≤
      ‖B.eight.measure (B.eightSites (Y u)) (refShape (Discrete.initial G H u)) (G u) l‖ *
        Real.exp (21*Real.log (z+1:ℝ)) := by
  filter_upwards [h.room g.1 a.pos b,a.begins g.1,g.fit a.pos] with u r p v
  have w := r.estimate p v
  rwa [chart,box_eq] at w

#print axioms Growing.fit
#print axioms Batch.Follows.room
#print axioms Batch.Positive.inside
#print axioms Batch.Follows.control

end YMCS.Marked.Corner.Clover
