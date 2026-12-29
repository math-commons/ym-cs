import PairSigned

/-!
# Reach every large cube with a bounded total change of the octet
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

open Elementary (atom upright mixed diagonal signal mixed_sign diagonal_sign)
variable {p₀ : Label} {τ : ℝ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {φ : StateWord → V} {L : CommonTime.Flow V}

variable {c₀ : Span}

lemma reach (p : 0 < n) (v : 4*n ≤ b) :
    ∃ k : ℕ, 2*(2*(2^k*n)) ≤ b ∧ b ≤ 4*(2*(2^k*n)) := by
  have q := (by omega : 0 < 4*n)
  have h : 1 ≤ b/(4*n) := (Nat.le_div_iff_mul_le q).mpr (by simpa using v)
  obtain ⟨k,i,j⟩ := exists_nat_pow_near h (by decide : 1 < (2:ℕ))
  have f := (Nat.le_div_iff_mul_le q).mp i
  have g : b < 2^(k+1)*(4*n) := lt_of_not_ge fun e =>
    j.not_ge ((Nat.le_div_iff_mul_le q).mpr e)
  rw [show 2^(k+1)*(4*n) = 4*(2*(2^k*n)) by ring] at g
  rw [show 2^k*(4*n) = 2*(2*(2^k*n)) by ring] at f
  exact ⟨k,f,g.le⟩

def Widens (l n : ℕ) (J : ℝ) :=
  ∀ a b d, n ≤ a → a ≤ 20*n → n ≤ b → b ≤ 20*n → 2*n ≤ d → d ≤ 20*n →
    ∀ᶠ w in BoxControl.fine, toll l a b n d w ≤ J^2

lemma Widens.cube (u : Widens l n J) (p : 1 ≤ J) (v : 2*n ≤ b) (y : b ≤ 4*n)
    (q : Room P n) (h : Full l P n n n H) :
    Full l P b b b (J^3*H) := by
  have g : n < b := by have := q.1;omega
  have a : J^2 ≤ J^8 := pow_le_pow_right₀ p (by decide)
  have e (x z : ℕ) (i : n ≤ x) (j : x ≤ b) (k : n ≤ z) (f : z ≤ b) :=
    (u x z b i (by omega) k (by omega) v (by omega)).mono fun _ t => t.trans a
  have t := (h.grow q g (e n n le_rfl g.le le_rfl g.le)).cycle
  have z := (t.grow q.spin_room g (e n b le_rfl g.le g.le le_rfl)).cycle
  have c := (z.grow q.spin_room.spin_room g (e b b g.le le_rfl g.le le_rfl)).cycle
  rwa [spin_three,show J*(J*(J*H))=J^3*H by ring] at c

#print axioms reach
#print axioms Widens.cube

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
