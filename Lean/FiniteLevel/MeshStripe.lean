import RayPins
/-!
# A strip of adjacent spatial cuts
Upper bounds for three longitudinal and two transverse curvatures
supply rounded logarithms on the entire strip.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace ConvexMesh

variable {A : ℕ → ℕ → ℝ} {L i : ℕ} {ε : ℝ}

structure Stripe (A : ℕ → ℕ → ℝ) (L : ℕ) (ε : ℝ) : Prop where
  positive : 0 < L
  sample : ∀ i, Samples (A i)
  mid : ∀ t, 1 ≤ t → t ≤ 3 → Mid (fun i => A i t)
  along : ∀ t, 1 ≤ t → t ≤ 3 → A 0 t + A (L+L) t - 2*A L t ≤ ε
  first : bend (A 0) ≤ ε
  last : bend (A L) ≤ ε

lemma Stripe.chord (h : Stripe A L ε) (w : i ≤ L) {t : ℕ}
    (a : 1 ≤ t) (b : t ≤ 3) :
    -ε ≤ A i t - ray (A 0 t) (A L t) L i ∧ A i t - ray (A 0 t) (A L t) L i ≤ 0 :=
  (h.mid t a b).chord h.positive (h.along _ a b) w

lemma Stripe.bend (h : Stripe A L ε) (w : i ≤ L) :
    ConvexMesh.bend (A i) ≤ 3*ε := by
  have v := ray_le h.first h.last h.positive w
  rw [show ray (ConvexMesh.bend (A 0)) (ConvexMesh.bend (A L)) L i =
    ray (A 0 1) (A L 1) L i + ray (A 0 3) (A L 3) L i -
      2 * ray (A 0 2) (A L 2) L i by unfold ConvexMesh.bend ray; ring] at v
  unfold ConvexMesh.bend
  linarith only [v,(h.chord w (t:=1) (by decide) (by decide)).2,
    (h.chord w (t:=3) (by decide) (by decide)).2,(h.chord w (t:=2) (by decide) (by decide)).1]

lemma Stripe.head (h : Stripe A L ε) (w : i ≤ L) :
    |headLog (A i) - ray (headLog (A 0)) (headLog (A L)) L i| ≤ 2*ε := by
  rw [show ray (headLog (A 0)) (headLog (A L)) L i =
      2*ray (A 0 1) (A L 1) L i - ray (A 0 2) (A L 2) L i by unfold headLog ray; ring]
  have a := h.chord w (t:=1) (by decide) (by decide)
  have b := h.chord w (t:=2) (by decide) (by decide)
  unfold headLog
  exact abs_le.mpr ⟨by linarith only [a,b],by linarith only [a,b]⟩

theorem Stripe.rounds (h : Stripe A L ε) (s : ε ≤ 1/128) :
    Rounds (headLog (A 0)) (headLog (A L)) L ε := by
  intro i w
  obtain ⟨d,p,a⟩ := (h.sample i).round (h.bend w) s
  have t := abs_le.mp (h.head w)
  exact ⟨d,p,abs_le.mpr ⟨by linarith only [abs_le.mp a,t],by linarith only [abs_le.mp a,t]⟩⟩
end ConvexMesh

#print axioms ConvexMesh.Stripe.chord
#print axioms ConvexMesh.Stripe.bend
#print axioms ConvexMesh.Stripe.head
#print axioms ConvexMesh.Stripe.rounds

end FiveBox
end YMCS.Marked.FiniteLevel
