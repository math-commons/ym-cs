import PairSurvival

/-!
# A nonzero shrinking-scale coefficient forces excitations at unbounded energies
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

theorem LocalTest.active [U.NeBot] (a : LocalTest U l c₀ A D z) (s : Scalar l r)
    (t : Tendsto D U (𝓝 0)) (w : 0 < z) : Survives l := by
  obtain ⟨B,_,p⟩ := a.estimate
  exact recurring s t a.room p (half_pos w) (a.pair.mono fun _ y =>
    (y.eventually (le_mem_nhds (half_lt_self w))).frequently)

theorem LocalTest.high [U.NeBot] [CompleteSpace V] (a : LocalTest U l c₀ A D z) (s : Scalar l r)
    (t : Tendsto D U (𝓝 0)) (w : 0 < z) (g : Theory l L φ) : High L :=
  (Doubling.high_iff s g).mpr (a.active s t w)

theorem single_box (s : Scalar l r) (t : Tendsto D U (𝓝 0))
    (h : ∀ᶠ i in U, Valid (A i) ∧ Free.Fits (A i) c₀ ∧ 0 < D i)
    (b : ∀ᶠ i in U, D i * source l c₀ (A i) ≤ C)
    (p : Controls l c₀ n ε) (v : ε*C < z)
    (a : ∃ᶠ i in U, z ≤ D i * pairView l (A i) (2*n)) :
    Survives l := by
  by_contra y
  obtain ⟨B,q⟩ := inactive_bound s y m
  have f := t.mul_const B
  rw [zero_mul] at f
  obtain ⟨i,j,g,x,r⟩ := (a.and_eventually
    (h.and (b.and (f.eventually (gt_mem_nhds (sub_pos.mpr v)))))).exists
  have d := mul_le_mul_of_nonneg_left ((abs_le.mp (p.2 g.1 g.2.1)).2) g.2.2.le
  rw [mul_left_comm] at d
  have c := d.trans (mul_le_mul_of_nonneg_left x p.1)
  linarith only [j,c,mul_le_mul_of_nonneg_left (q _ g.1) g.2.2.le,r]

#print axioms LocalTest.active
#print axioms LocalTest.high
#print axioms single_box

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
