import SpanPinned
/-!
# Both effective edge counts stay close to the same log intercept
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

open FiveBox.ConvexMesh
variable {f : ℕ → ℝ} {N H : ℕ}
open Corner (Edge Within)

lemma Counts.near (h : Counts L C ε p q z) (e : 0 ≤ ε)
    (a : |p-q| ≤ 300*ε) (b : |q-z| ≤ 300*ε) :
    q - 301*ε ≤ C ∧ C ≤ q + 300*ε := by
  have u : 0 < mass L := by unfold mass; positivity
  constructor
  · have f := mix_le L (by linarith only [abs_le.mp a] : q-300*ε ≤ p)
      (by linarith only [e] : q-300*ε ≤ q) (by linarith only [abs_le.mp b] : q-300*ε ≤ z)
    rw [mix_same] at f
    linarith only [le_of_mul_le_mul_left (f.trans h.high) u]
  have f := mix_le L (by linarith only [abs_le.mp a] : p ≤ q+300*ε)
    (by linarith only [e] : q ≤ q+300*ε) (by linarith only [abs_le.mp b] : z ≤ q+300*ε)
  rw [mix_same] at f
  exact le_of_mul_le_mul_left (h.low.trans f) u

def Aligned (F : Logs) (L : ℕ) (C ε : ℝ) :=
  ∀ x y, Edge L x → Edge L y → |edgeLog F L x y - C| ≤ 601*ε

lemma aligned (B : Schedule) (l j : ℕ) (k : 3 ≤ L) (g : c+c = L+1)
    (h₀ : exp (number (B.logs l j) L) ≤ (r:ℝ)+1/8)
    (s : 512*(3*delta (B.logs l j) L c)*(8*((r:ℝ)+1)) ≤ 1)
    (t : mesh r L ≤ steps B j L) :
    Aligned (B.logs l j) L (number (B.logs l j) L) (delta (B.logs l j) L c) := by
  have e := span_nonneg B l j k g
  have v : 3*delta (B.logs l j) L c ≤ 1/128 := by
    have y := le_mul_of_one_le_right (by positivity : 0 ≤ 512*(3*delta (B.logs l j) L c))
      (show 1 ≤ 8*((r:ℝ)+1) by linarith [Nat.cast_nonneg (α:=ℝ) r])
    linarith only [y,s]
  have d := counts B l j k g
  have first := round_edge B l j k g (.inl rfl) v
  have last := round_edge B l j k g (.inr rfl) v
  have sym := B.h_reverse l j (by omega : 0 < L) one_pos
  rw [sym] at last
  obtain ⟨a,b⟩ := d.binds k h₀ e s first last (Nat.mul_pos (by omega) (B.count_pos j)) t
  have n := d.near e a b
  intro x y u w
  have h := fits_log B l j k g u w
  rw [abs_le]
  rcases u with rfl|rfl <;> rcases w with rfl|rfl <;>
    constructor <;> linarith only [e,abs_le.mp a,abs_le.mp b,n,h,sym]

#print axioms Counts.near
#print axioms aligned

end YMCS.Marked.FiniteLevel.WindowTest
