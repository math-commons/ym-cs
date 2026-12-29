import PairBridge

/-!
# The fourth root of one eight-copy reading controls the entire time-pair error
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

variable {u v : ℝ}

open Free
variable {a b c d : ℕ}
open BoxControl (small quoted)
open LimitRank (Fast pref)
variable {z μ : ℝ} {E : ℕ → ℝ}


variable {q o : ℕ}

def cap (l : ℕ) (P : Plan m) (n : ℕ) := √(√‖FiniteRead.octet l P n‖)

lemma cap_nn (l : ℕ) (P : Plan m) (n : ℕ) : 0 ≤ cap l P n := Real.sqrt_nonneg _

lemma cap_power (l : ℕ) (P : Plan m) (n : ℕ) :
    cap l P n ^ 4 = ‖FiniteRead.octet l P n‖ := by
  rw [cap,show 4=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (norm_nonneg _)]

lemma below (h : Valid P) (q : Room P n) (p : √(cap l P n) < H) :
    Full l P n n n H := by
  have y := pow_lt_pow_left₀ p (Real.sqrt_nonneg _) (by decide : (8:ℕ) ≠ 0)
  rw [show 8=2*4 by decide,pow_mul,Real.sq_sqrt (cap_nn ..),cap_power] at y
  exact (octet_limit l h q).norm.eventually (ge_mem_nhds y)

def Bounds (l n : ℕ) (ε : ℝ) :=
  0 ≤ ε ∧ ∀ {m} {P : Plan m}, Valid P → Room P n →
    |pairView l P (2*n) - ‖InfiniteBox.gram l P P‖| ≤ ε * cap l P n

theorem Chain.exact (u : Chain l J E n) (s : Scalar l r) :
    Bounds l n (2*cost J*E n) := by
  have y := (u.stages n le_rfl).1
  refine ⟨mul_nonneg (mul_nonneg zero_le_two (cost_nn y.one)) y.nn,?_⟩
  intro m P h q
  have a : Tendsto id (𝓝[>] (√(cap l P n))) (𝓝 (√(cap l P n))) := nhdsWithin_le_nhds
  have b := (a.pow 2).const_mul (2*cost J*E n)
  rw [Real.sq_sqrt (cap_nn ..)] at b
  refine ge_of_tendsto b ?_
  filter_upwards [self_mem_nhdsWithin] with x p
  exact u.bridge s h q ((Real.sqrt_nonneg _).trans (le_of_lt p)) (below h q p)

theorem uniform (s : Scalar l r) :
    ∃ C : ℕ → ℝ, Tendsto C atTop (𝓝 0) ∧ ∀ᶠ n in atTop, Bounds l n (C n) := by
  obtain ⟨J,E,v,b⟩ := chains s
  exact ⟨_,by simpa only [mul_zero] using v.const_mul (2*cost J),
    b.mono fun _ h => h.exact s⟩

#print axioms cap_nn
#print axioms cap_power
#print axioms below
#print axioms Chain.exact
#print axioms uniform

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
