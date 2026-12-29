import WideShift
/-!
# Odd-sector exclusion shared by every even width
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}


lemma double_width (h : Grid (B.logs l j) p C r) (d : B.Exchange l j U)
    (u : 0 < n) (m : 2*n ≤ spanAt r) (v : 0 < y) (b : y ≤ spanAt r) :
    Light B l j p U (2*n) y ↔ Light B l j p U 2 y := by
  have t : 1*(2*n) ≤ spanAt r := by simpa using m
  have g : n*2 ≤ spanAt r := by omega
  have a : 2 ≤ spanAt r := by omega
  have P : 0 < 2*n := by positivity
  have A := h.cells 1 _ _ one_pos P v (by omega) b
  have T := h.cells n 2 y u two_pos v (by omega) b
  have k := exchange d p u v
  unfold shift at k
  constructor
  · intro w
    have s := small h P v m b w one_pos
    apply excluded h (line p B l j 2 y) two_pos v b u g
    have r₁ := (abs_le.mp A).1
    have r₂ := (abs_le.mp T).2
    unfold FiveBox.tiny at r₁ r₂ s
    linarith only [r₁,r₂,k,s]
  · intro w
    have s := small h two_pos v a b w u
    apply excluded h (line p B l j (2*n) y) P v b one_pos t
    have r₁ := (abs_le.mp A).2
    have r₂ := (abs_le.mp T).1
    unfold FiveBox.tiny at r₁ r₂ s
    linarith only [r₁,r₂,k,s]

def Long (B : Schedule) (l j r : ℕ) (p : ℝ) (U : Modes) :=
  ∀ y : ℕ, 2 ≤ y → y ≤ spanAt r → ∃ q : ℕ, 0 < q ∧ 2*q ≤ spanAt r ∧ Light B l j p U (2*q) y

theorem all_light (h : Grid (B.logs l j) p C r) (d : B.Exchange l j U)
    (a : Long B l j r p U)
    (i : 2 ≤ x) (k : x ≤ spanAt r) (e : Even x) (v : 2 ≤ y) (w : y ≤ spanAt r) :
    Light B l j p U x y := by
  obtain ⟨n,u,m,b⟩ := a y v w
  obtain ⟨z,rfl⟩ := e
  rw [← two_mul] at i k ⊢
  have q := two_pos.trans_le v
  exact (double_width h d (by omega : 0 < z) k q w).mpr ((double_width h d u m q w).mp b)

#print axioms double_width
#print axioms all_light

end YMCS.Marked.FiniteLevel.WindowTest
