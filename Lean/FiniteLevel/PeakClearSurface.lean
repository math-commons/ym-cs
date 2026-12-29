import PeakClearLayer
/-!
# A uniformly cheap shell within a fixed multiple of the test radius
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}

theorem surface (o : Site M) (hh : 0 < h) (sm : h ≤ 1) (hs : 1 ≤ s) :
    ∃ R, s ≤ R ∧ R+8 ≤ 17*s ∧ h^3*(shell o h R).card ≤ 51^3*s^2 := by
  let n := ⌈s⌉₊
  have sp : 0 < s := by linarith
  have np : s ≤ n := Nat.le_ceil _
  have ne : 0 < n := Nat.ceil_pos.mpr sp
  have nl : (n:ℝ) < s+1 := Nat.ceil_lt_add_one sp.le
  let f (k : ℕ) := volumeAt o h (s+8*k)
  have z : f n ≤ n*(51^3*s^2) := by
    refine (zone_card o hh (show h ≤ s+8*n by linarith)).trans ?_
    have a := pow_le_pow_left₀ (by positivity : 0 ≤ 3*(s+8*n))
      (show 3*(s+8*n) ≤ 51*s by linarith) 3
    exact a.trans (by linarith only [mul_le_mul_of_nonneg_right np (sq_nonneg s)])
  have p : 0 ≤ f 0 := by unfold f volumeAt; positivity
  obtain ⟨k,hk,hv⟩ := cheap_step f ne p z
  have a : (k:ℝ)+1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hk)
  refine ⟨s+8*k,by linarith,by linarith,?_⟩
  rw [shell_card,show s+8*k+8 = s+8*((k+1:ℕ):ℝ) by push_cast; ring]
  exact hv

#print axioms surface

end YMCS.Peak.Lattice
