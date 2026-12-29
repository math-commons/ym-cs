import LadderWave
/-!
# Recutting a multiple of the common dyadic width uses only ordinary rectangles
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Ladder
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
open Momentum Projection
variable {W : Shifts} {A : Sectors}

theorem recut (S : System B l j) (h : Q*1 ∣ 2^n) (v : 0 < a)
    (z : 2 ≤ y) {c M k : ℕ} (p : 0 < c) (q : 0 < M) (m : Even M)
    (e : c*(M*2^k) = Q) :
    ∃ D : Recut (Momentum.canonical h) (bins S a Q y) c M (2^k),
      ∑ i ∈ range (M*2^k), D.weights i = primed (B.logs l j) (a*c,M*2^k,y) := by
  have u : 0 < M*2^k := by positivity
  have b := m.mul_right (2^k)
  have t : 0 < y := by omega
  have o : M*2^k ∣ 2^n := dvd_trans ⟨c,by rw [Nat.mul_one,Nat.mul_comm _ c,e]⟩ h
  have w : 0 < Q := e ▸ Nat.mul_pos p u
  have l : Even Q := e ▸ b.mul_left c
  have compatible (i : ℤ) : (Momentum.canonical h).χ (c*i) = (Momentum.canonical o).χ i := by
    simp only [Momentum.canonical,Nat.mul_one,← e,Momentum.scale p]
  have read (i : ℕ) (g : Odd i) (r : i < M*2^k) :
      Projection.trace (Momentum.canonical h) (bins S a Q y) (c*(i:ℤ)) =
        Projection.trace (Momentum.canonical o) (extend (S.sectors (M*2^k) y) (a*c))
          ((Momentum.canonical o).inv i) := by
    rw [bins,source,folded h v,← S.law.read _ _ _ one_pos (by positivity) t (l.mul_left a),
      S.law.trace (Nat.mul_pos v p) u t b o rfl]
    have j₁ := S.shape.recut (a*c) _ y i (by positivity) u b z g r _ (invert o g)
    rw [Nat.mul_assoc,e,Nat.cast_mul,mul_assoc] at j₁
    exact j₁
  exact ⟨⟨Momentum.canonical o,extend (S.sectors (M*2^k) y) (a*c),
      S.label.nn (Nat.mul_pos v p) u t b,compatible,read⟩,
    S.law.extend_sum (Nat.mul_pos v p) u t b⟩

#print axioms recut
end YMCS.Marked.FiniteLevel.Ladder
