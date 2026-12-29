import PairPositions

/-!
# A one-scale signal using at most eight copies at a time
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

def lower (l n : ℕ) (ε : ℝ) (p : Label) (t : ℝ) :=
  pairView l (siteWord p t) (2*n) - ε * cap l (siteWord p t) n

def higher (l n : ℕ) (ε : ℝ) (p : Label) (t : ℝ) :=
  pairView l (siteWord p t) (2*n) + ε * cap l (siteWord p t) n

lemma Bounds.interval (b : Bounds l n ε) (g : Theory l L φ)
    (e : parity 2 p₀ = 1) (v : 0 < τ) (h : 1 < (n:ℝ)/3) (q : τ < (n:ℝ)/3) :
    (plane l (upright p₀ τ)).re ∈ Set.Icc (lower l n ε p₀ τ) (higher l n ε p₀ τ) := by
  have u := b.2 (site_valid p₀ v) (site_room p₀ v h q)
  rw [site_mean g p₀ e v,abs_le] at u
  unfold lower higher
  constructor <;> linarith

def Pass (l n : ℕ) (ε : ℝ) :=
  2 < (n:ℝ)/3 ∧ (0 < lower l n ε mixed 1 ∨
    higher l n ε diagonal 2 < lower l n ε diagonal 1)

theorem Pass.active (p : Pass l n ε) (s : Scalar l r) (b : Bounds l n ε) : Survives l := by
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := construct s
  have t : 1 < (n:ℝ)/3 := by linarith [p.1]
  apply (Elementary.choice_iff s).mpr
  rcases p.2 with y|y
  · refine ⟨true,?_⟩
    rw [Elementary.signal_odd]
    exact y.trans_le (b.interval g mixed_sign one_pos t t).1
  refine ⟨false,?_⟩
  rw [Elementary.signal_even,sub_pos]
  exact lt_of_le_of_lt (b.interval g diagonal_sign two_pos t p.1).2
    (y.trans_le (b.interval g diagonal_sign one_pos t t).1)

#print axioms Bounds.interval
#print axioms Pass.active

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
