import ParityRead
import OrdinaryExchange
/-!
# A scalar criterion for the half-period cuts
A family of shifted numbers and positive Fourier moments suffices.
The proof constructs the odd sets on the existing Wilson lists.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Momentum
open ShortTrace

abbrev Sectors := (x : ℕ) → ℕ → Fin x → ℕ → ℝ
abbrev Shifts := ℕ → ℕ → ℕ → ℤ → ℂ

structure Resolution (F : Logs) (W : Shifts) (A : Sectors) : Prop where
  sectors : ∀ x y, 0 < x → 0 < y → Even x → ∀ s, Moments (A x y s)
  total : ∀ t x y, 0 < t → 0 < x → 0 < y → Even x →
    ∑ s, A x y s t = primed F (t,x,y)
  read : ∀ t x y, 0 < t → 0 < x → 0 < y → Even x → ∀ m : ℤ,
    W t x y m = wave (A x y) t m

structure Geometry (W : Shifts) : Prop where
  half : ∀ t x y, 0 < t → 0 < x → 0 < y → W t (2*x) y x = W x (2*t) y t
  third : ∀ t x, 0 < t → 0 < x → Moments (fun y => (W t (2*x) y x).re)
  recut : ∀ c d y u : ℕ, 0 < c → 0 < d → Even d → 2 ≤ y → Odd u → u < d →
    ∀ m : ℤ, Int.ModEq (d:ℤ) ((u:ℤ)*m) 1 →
      W 1 (c*d) y (c*u) = W c d y m

variable {B : Schedule} {l j t x y : ℕ} {A : Sectors} {W : Shifts}
    {U : Modes}

def Labels (B : Schedule) (l j : ℕ) (A : Sectors) (U : Modes) :=
  ∀ x y, 0 < x → 0 < y → Even x →
    ∃ T, Partition.Tagged (A x y) (B.scaledWeights l j x y) T ∧ U x y = oddList T

theorem Resolution.labels (h : Resolution (B.logs l j) W A) :
    ∃ U, Labels B l j A U := by
  suffices ∀ x y, ∃ I : Set ℕ, 0 < x → 0 < y → Even x →
      ∃ T, Partition.Tagged (A x y) (B.scaledWeights l j x y) T ∧ I = oddList T by
    choose U a using this
    exact ⟨U,a⟩
  intro x y
  by_cases e : 0 < x ∧ 0 < y ∧ Even x
  · obtain ⟨p,q,r⟩ := e
    haveI : NeZero x := ⟨p.ne'⟩
    have b := B.line l j x y
    have pad : Padded (fun t => ∑ s, A x y s t) (B.scaledWeights l j x y) := by
      refine ⟨b.1,b.2.1,fun t a => ?_⟩
      dsimp only
      rw [h.total t x y a p q r]
      exact b.2.2 t a
    obtain ⟨T,v⟩ := Partition.from_moments (h.sectors x y p q r) pad
    exact ⟨oddList T,fun _ _ _ => ⟨T,v,rfl⟩⟩
  exact ⟨∅,fun p q r => (e ⟨p,q,r⟩).elim⟩

theorem Labels.half (v : Labels B l j A U) (h : Resolution (B.logs l j) W A)
    (p : 0 < t) (q : 0 < x) (r : 0 < y) :
    B.shift l j U t (2*x) y = (W t (2*x) y x).re := by
  have a : 0 < 2*x := by omega
  obtain ⟨T,b,e⟩ := v (2*x) y a r (even_two_mul x)
  rw [h.read t _ y p a r (even_two_mul x),parity_read b p q rfl,
      h.total t _ y p a r (even_two_mul x),Schedule.shift,Schedule.oddSum,e]

theorem Labels.tilted (v : Labels B l j A U) (h : Resolution (B.logs l j) W A)
    (g : Geometry W) : B.Tilted l j U := by
  constructor
  · intro t x y p q r
    rw [v.half h p q r,v.half h q p r,g.half _ _ _ p q r]
  rintro t y p q ⟨x,e⟩
  rw [← two_mul] at e
  subst y
  have r : 0 < x := by omega
  obtain ⟨a,b,d⟩ := g.third t x p r
  refine ⟨a,b,fun z u => ?_⟩
  dsimp only
  rw [v.half h p r u]
  exact d z u

end Momentum

#print axioms Momentum.Resolution.labels
#print axioms Momentum.Labels.half
#print axioms Momentum.Labels.tilted

end FiveBox
end YMCS.Marked.FiniteLevel
