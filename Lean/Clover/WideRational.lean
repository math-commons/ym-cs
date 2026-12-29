import WideExchange
/-!
# Rational recuts exclude the odd heavy spectrum after rebasing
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


open FiveBox.Projection
lemma bound (h : Grid (B.logs l j) p C r)
    (u : 0 < t) (v : 0 < x) (z : 0 < y) (g : t*x = Q)
    (a : Q ≤ spanAt r) (b : y ≤ spanAt r) :
    primed (B.logs l j) (t,x,y) ≤ ((r:ℝ)+1) / change (B.logs l j) p Q y := by
  have e := (abs_le.mp (h.cells t x y u v z (by omega) b)).2
  rw [reprime,multiplier _ p (by omega : t*x=1*Q),pow_one] at e
  rw [le_div_iff₀ (show 0 < change (B.logs l j) p Q y from exp_pos _),mul_comm]
  unfold FiveBox.tiny at e
  linarith only [h.count,e]

theorem long (u : B.RationalCuts l j r U)
    (a : Grid (B.logs l j) p C r) : Long B l j r p U := by
  obtain ⟨n,h,v,w,data⟩ := u
  have ell : 64*((r:ℝ)+1) ≤ 2^n := by exact_mod_cast v
  have even : Even (2^n*2^n) := by
    obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [e,pow_succ']
    exact (even_two_mul _).mul_right _
  obtain ⟨q,e⟩ := even
  rw [← two_mul] at e
  have pos : 0 < 2^n*2^n := by positivity
  intro y i₀ z
  refine ⟨q,by omega,by omega,?_⟩
  rw [← e]
  obtain ⟨D⟩ := data y i₀ z
  intro i b
  obtain ⟨s,d,o,g⟩ := D.odd i b
  have y0 : 0 < y := by omega
  let Q := 2^n*2^n
  let A := change (B.logs l j) p Q y
  have α : 0 < A := exp_pos _
  have z₀ := bound a one_pos pos y0 (one_mul _) w z
  rw [← D.sum] at z₀
  have m := sector (f:=D.f) rfl d o z₀ (by change 0 ≤ ((r:ℝ)+1)/A; positivity) (by
    intro c M k ip jp ev dv prod
    obtain ⟨R,t⟩ := D.recut c M k ip jp ev dv prod
    exact ⟨R,t.trans_le (bound a ip (by positivity) y0 prod w z)⟩)
  have f : (2:ℝ)^n * (2:ℝ)^n * D.A s ≤ 16*(((r:ℝ)+1)/A)*2^n := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using m
  have a₀ : A * D.A s ≤ 1/4 := by
    have c : 0 < (2:ℝ)^n := by positivity
    have w₀ : (2:ℝ)^n * D.A s ≤ 16*(((r:ℝ)+1)/A) := by
      exact le_of_mul_le_mul_left (by linarith only [f]) c
    rw [← mul_div_assoc,le_div_iff₀ α] at w₀
    apply le_of_mul_le_mul_left _ c
    linarith only [w₀,ell,Nat.cast_nonneg (α:=ℝ) r]
  exact (mul_le_mul_of_nonneg_left g α.le).trans (a₀.trans (by norm_num))

#print axioms long

end YMCS.Marked.FiniteLevel.WindowTest
