import MovingGrowth

/-!
# Use one larger box to compare two consecutive cubes with uniform error
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)
variable {E X Y Z : ℝ}
variable {ξ : Locations m} {U : Set (Locations m)} {j : ℕ}

def Attaches (l j : ℕ) (C μ H : ℝ) :=
  ∀ M : ℝ, ∀ᶠ n in atTop, ∀ {m : ℕ} (P : Plan m), Start l P j C →
    ∀ L, Range n M L → Inside P L ∧ dist (physical l P L) (view l P n n n) ≤ H*exp (-μ)^n

theorem uniform_slab (s : Scalar l r) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ᶠ j in atTop, ∀ C : ℝ, 0 ≤ C →
      ∃ H : ℝ, 0 ≤ H ∧ Attaches l j C μ H := by
  obtain ⟨b,y⟩ := uniform_growth s
  obtain ⟨Z₀,z,d,μ,f,p,_,v,g⟩ := s
  refine ⟨μ/8,by positivity,?_⟩
  filter_upwards [y] with j w
  intro C h
  refine ⟨cost3 C ((3*(d:ℝ))^2) (32*pref d),by unfold cost3; positivity,fun M => ?_⟩
  filter_upwards [eventually_ge_atTop (2*j),polynomial_cost (show 0 < μ/4 by positivity) b,
    charges f g v p M] with n a k q
  intro m P J L e
  have o := J.2.1.mono (show j ≤ n by omega)
  have u := (w P h J n a).mono (mul_le_mul_of_nonneg_left k h)
  refine ⟨e.inside o J.1,?_⟩
  have B := to_cube o u (by positivity) (sq_nonneg _) q J.1 e
  rwa [cost3_eq] at B

lemma link_ranges (a : 2 ≤ n) : Range n 3 (periods (3*n) (3*n) (3*n)) ∧
    Range (n+1) 3 (periods (3*n) (3*n) (3*n)) := by
  have b : (2:ℝ) ≤ n := by exact_mod_cast a
  have e (i : Axis) : periods (3*n) (3*n) (3*n) i = length (3*n) := by
    fin_cases i <;> rfl
  constructor <;> intro i <;> rw [e] <;> unfold BoxControl.length <;>
    push_cast <;> constructor <;> linarith


lemma Attaches.step (h : Attaches l j C μ H) (v : 0 < μ) (a : 0 ≤ H) :
    ∀ᶠ n in atTop, ∀ {m : ℕ} (P : Plan m), Start l P j C →
      dist (view l P n n n) (view l P (n+1) (n+1) (n+1)) ≤ 2*H*exp (-μ)^n := by
  filter_upwards [h 3,(tendsto_add_atTop_nat 1).eventually (h 3),eventually_ge_atTop 2] with n b c q
  intro m P w
  have e := exp_lt_one_iff.mpr (neg_neg_of_pos v)
  obtain ⟨x,y⟩ := link_ranges q
  have i := (b P w _ x).2
  have k := (c P w _ y).2
  rw [dist_comm] at i
  refine (dist_triangle _ _ _).trans ((add_le_add i k).trans ?_)
  rw [two_mul,add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (exp_pos _).le e.le (Nat.le_succ _)) a)

#print axioms uniform_slab
#print axioms link_ranges
#print axioms Attaches.step

end YMCS.Marked.InfiniteBox
