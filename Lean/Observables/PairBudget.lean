import PairCrossFace

/-!
# A common price bound for the shorter box and the two spatial moves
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

structure Budget (l n : ℕ) (J ε : ℝ) : Prop where
  pos : 0 < n
  one : 1 ≤ J
  nn : 0 ≤ ε
  fee : ∀ a b c, n ≤ a → a ≤ 4*n → n ≤ b → b ≤ 4*n → n ≤ c → c ≤ 2*n →
    ∀ᶠ w in BoxControl.fine, toll l a b c (2*c) w ≤ J^2
  price : ∀ a b, 2*n ≤ a → a ≤ 4*n → 2*n ≤ b → b ≤ 4*n →
    ∀ᶠ w in BoxControl.fine, |quoted l a b (2*n) (4*n) w| ≤ ε^2

lemma Budget.rise (u : Budget l n J ε) (h : Full l P a b c H) (v : Room P c)
    (a₀ : n ≤ a) (a₁ : a ≤ 4*n) (b₀ : n ≤ b) (b₁ : b ≤ 4*n)
    (c₀ : n ≤ c) (c₁ : c ≤ 2*n) :
    Full l P a b (2*c) (J*H) :=
  h.grow v (by have := v.1;omega) ((u.fee a b c a₀ a₁ b₀ b₁ c₀ c₁).mono fun _ p =>
    p.trans (pow_le_pow_right₀ u.one (by decide)))

lemma Budget.transverse (u : Budget l n J ε) (h : Full l P n n n H) (v : Room P n) :
    Full l P (2*n) (2*n) n (J*(J*H)) := by
  have a := u.rise h.cycle v.spin_room le_rfl (by omega) le_rfl (by omega) le_rfl (by omega)
  have b := (u.rise a.cycle v.spin_room.spin_room le_rfl (by omega)
    (by omega) (by omega) le_rfl (by omega)).cycle
  rwa [spin_three] at b

lemma Budget.double (u : Budget l n J ε) (h : Full l P n n n H) (v : Room P n) :
    Full l P (2*n) (2*n) (2*n) (J^3*H) := by
  rw [show J^3*H=J*(J*(J*H)) by ring]
  exact u.rise (u.transverse h v) v (by omega) (by omega) (by omega)
    (by omega) le_rfl (by omega)

#print axioms Budget.rise
#print axioms Budget.transverse
#print axioms Budget.double

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
