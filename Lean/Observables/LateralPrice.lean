import LateralActual

/-!
# An exponential bound on the cost of changing a signed strip length
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α A B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {G : ℕ → ℕ → ℝ}

variable {v w : ℕ}

open Pressure (latticePressure fixed_lattice perSite perSite_laws two_pos_nat)

variable {J N : ℕ}

lemma ratio_control (p : 1 ≤ A) (_q : 1 ≤ B) (r : 1 ≤ C)
    (v : A ≤ R) (a : |A-z| ≤ ε) (b : |B-z| ≤ ε) (c : |C-z| ≤ ε) (u : C ≤ R) :
    |A*B/C^2-1| ≤ 4*R*ε := by
  have w : 0 ≤ ε := (abs_nonneg _).trans a
  have g : 0 ≤ R := by linarith
  have i : |B-C| ≤ 2*ε := by rw [abs_le] at b c ⊢;constructor <;> linarith
  have j : |A-C| ≤ 2*ε := by rw [abs_le] at a c ⊢;constructor <;> linarith
  have t : 0 < C := by linarith
  rw [div_sub_one (pow_ne_zero 2 t.ne'),abs_div,abs_of_pos (pow_pos t _)]
  refine (div_le_self (abs_nonneg _) (one_le_pow₀ r)).trans ?_
  rw [show A*B-C^2 = A*(B-C)+C*(A-C) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos t,abs_of_pos (by linarith : 0 < A)]
  linarith only [mul_le_mul v i (abs_nonneg _) g,mul_le_mul u j (abs_nonneg _) g]

lemma price_shape (p : 0 ≤ β) (l x y t s : ℕ) :
    LengthChange.price β l x y t s =
      exp (Lattice.error β l (LengthChange.side t t) x y) *
      exp (Lattice.error β l (LengthChange.side s s) x y) /
      exp (Lattice.error β l (LengthChange.side t s) x y)^2 - 1 := by
  rw [Lattice.price_eq p,exp_sub,exp_add,two_mul,exp_add,sq]

theorem Thermodynamic.price (g : Thermodynamic β l d μ) (v : 1 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t in atTop, ∀ x ∈ Set.Icc t (K*t), ∀ y ∈ Set.Icc t (K*t),
      ∀ r s : ℕ, r+1 = t → s+1 ∈ Set.Icc t (K*t) →
        |LengthChange.price β l x y r s| ≤ B * exp (-μ*t) := by
  obtain ⟨D,p,w⟩ := g.heat (2*K) (by omega)
  refine ⟨4*(d+1)*D,by positivity,?_⟩
  filter_upwards [w,g.flat (2*K) (by omega) 1 one_pos,eventually_ge_atTop 2] with t h c o
  intro x a y b r s m z
  have l₀ : K*t ≤ 2*K*t := by rw [mul_assoc];omega
  have k : t ≤ K*t := Nat.le_mul_of_pos_left _ v
  have u := Set.Icc_subset_Icc (le_refl t) l₀
  have f (n) (i : n ∈ Set.Icc (2*t) (2*K*t)) :
      1 ≤ exp (Lattice.error β l n x y) ∧
      exp (Lattice.error β l n x y) ≤ d+1 ∧
      |exp (Lattice.error β l n x y)-d| ≤ D * exp (-μ*t) := by
    have p : 2 ≤ n := (by omega : 2 ≤ 2*t).trans i.1
    have y₀ := c n ⟨(by omega : t ≤ 2*t).trans i.1,i.2⟩ x (u a) y (u b)
    exact ⟨one_le_exp_iff.mpr (Lattice.error_nn g.nn p _ _ _),by linarith [(abs_lt.mp y₀).2],
      (error_control g.nn p l d x y).trans (h n i x (u a) y (u b))⟩
  obtain ⟨zl,zu⟩ := z
  have U := f (LengthChange.side r r) (by unfold LengthChange.side;rw [mul_assoc];constructor <;> omega)
  have V := f (LengthChange.side s s) (by unfold LengthChange.side;rw [mul_assoc];constructor <;> omega)
  have W := f (LengthChange.side r s) (by unfold LengthChange.side;rw [mul_assoc];constructor <;> omega)
  rw [price_shape g.nn,mul_assoc (4 * ((d:ℝ)+1))]
  exact ratio_control U.1 V.1 W.1 U.2.1 U.2.2 V.2.2 W.2.2 W.2.1

#print axioms ratio_control
#print axioms price_shape
#print axioms Thermodynamic.price

end YMCS.Five.Exterior.Counts
