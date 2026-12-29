import PairExact

/-!
# One common arbitrarily fine signed mesh for all the readings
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

def rawCap (l n : ℕ) (P : Plan m) (w : Mesh 1) :=
  √(√‖observation l P n n n univ w‖)

def rawLow (l n : ℕ) (ε : ℝ) (p : Label) (t : ℝ) (w : Mesh 1) :=
  cubePair l (siteWord p t) (2*n) w - ε * rawCap l n (siteWord p t) w

def rawHigh (l n : ℕ) (ε : ℝ) (p : Label) (t : ℝ) (w : Mesh 1) :=
  cubePair l (siteWord p t) (2*n) w + ε * rawCap l n (siteWord p t) w

def advantage (l n : ℕ) (ε : ℝ) (w : Mesh 1) :=
  max (rawLow l n ε mixed 1 w) (rawLow l n ε diagonal 1 w - rawHigh l n ε diagonal 2 w)

def Signed (l n : ℕ) (ε : ℝ) :=
  2 < (n:ℝ)/3 ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ w in BoxControl.fine, δ ≤ advantage l n ε w

lemma raw_bounds (l : ℕ) (ε : ℝ) (p : Label) (v : 0 < τ) (h : 1 < (n:ℝ)/3)
    (q : τ < (n:ℝ)/3) :
    Tendsto (rawLow l n ε p τ) BoxControl.fine (𝓝 (lower l n ε p τ)) ∧
    Tendsto (rawHigh l n ε p τ) BoxControl.fine (𝓝 (higher l n ε p τ)) := by
  have g := site_room p v h q
  have y := site_valid p v
  have b := read_cube l y (g.mono (by omega : n ≤ 2*n))
  have t := (octet_limit l y g).norm.sqrt.sqrt.const_mul ε
  exact ⟨b.sub t,b.add t⟩

theorem signed_iff : Signed l n ε ↔ Pass l n ε := by
  haveI := BoxControl.fine_live
  apply and_congr_right
  intro t
  have h : 1 < (n:ℝ)/3 := by linarith
  have y := (raw_bounds l ε mixed one_pos h h).1.max
    ((raw_bounds l ε diagonal one_pos h h).1.sub (raw_bounds l ε diagonal two_pos h t).2)
  rw [show higher l n ε diagonal 2 < lower l n ε diagonal 1 ↔
    0 < lower l n ε diagonal 1 - higher l n ε diagonal 2 from sub_pos.symm,← lt_max_iff]
  constructor
  · rintro ⟨δ,z,b⟩
    exact z.trans_le (ge_of_tendsto_of_frequently y b)
  intro z
  obtain ⟨δ,v,w⟩ := exists_between z
  exact ⟨δ,v,(y.eventually (le_mem_nhds w)).frequently⟩

theorem physical (s : Scalar l r) : ∃ E, Schedule l E ∧
    (Survives l ↔ ∃ n, Bounds l n (E n) ∧ Signed l n (E n)) ∧
    (Survives l ↔ ∀ᶠ n in atTop, Signed l n (E n)) := by
  simp only [signed_iff]
  exact exact_test s

#print axioms raw_bounds
#print axioms signed_iff
#print axioms physical

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
