import PairSource

/-!
# A bounded eight-point function and two-point asymptotics along cofinal cubes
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

structure LocalTest (U : Filter ι) (l : ℕ) (c : Span) (A : ι → Plan m) (D : ι → ℝ)
    (z : ℝ) : Prop where
  room : ∀ᶠ i in U, Valid (A i) ∧ Free.Fits (A i) c ∧ 0 < D i
  bounded : ∃ C : ℝ, ∀ᶠ i in U, D i ^ 4 * ‖free_octet l (A i) c‖ ≤ C
  pair : ∃ᶠ n in atTop, Tendsto (fun i => D i * pairView l (A i) (2*n)) U (𝓝 z)

lemma LocalTest.estimate (a : LocalTest U l c₀ A D z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in U, D i * source l c₀ (A i) ≤ B := by
  obtain ⟨C,y⟩ := a.bounded
  refine ⟨max C 1,le_trans zero_le_one (le_max_right ..),?_⟩
  filter_upwards [y,a.room] with i b h
  have x : 0 ≤ D i * source l c₀ (A i) := mul_nonneg h.2.2.le (Real.sqrt_nonneg _)
  apply (pow_le_pow_iff_left₀ x (zero_le_one.trans (le_max_right C 1))
    (by decide : 4 ≠ 0)).mp
  rw [mul_pow,source_four]
  exact b.trans ((le_max_left C 1).trans (le_self_pow₀ (le_max_right C 1) (by decide)))

theorem LocalTest.limit (a : LocalTest U l c₀ A D z) (s : Scalar l r) :
    Tendsto (fun i => D i * ‖InfiniteBox.gram l (A i) (A i)‖) U (𝓝 z) := by
  obtain ⟨E,t,p⟩ := fixed s c₀
  obtain ⟨B,_,q⟩ := a.estimate
  refine Metric.tendsto_nhds.mpr fun ε h => ?_
  have y := t.mul_const B
  rw [zero_mul] at y
  obtain ⟨n,g,b,w⟩ := (a.pair.and_eventually (p.and
    (y.eventually (gt_mem_nhds (half_pos h))))).exists
  filter_upwards [a.room,q,Metric.tendsto_nhds.mp g _ (half_pos h)] with i e f k
  refine (dist_triangle _ (D i * pairView l (A i) (2*n)) _).trans_lt ?_
  rw [dist_comm,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos e.2.2]
  have v := mul_le_mul_of_nonneg_left (b.2 e.1 e.2.1) e.2.2.le
  rw [mul_left_comm] at v
  have j := v.trans (mul_le_mul_of_nonneg_left f b.1)
  exact (add_lt_add (j.trans_lt w) k).trans_eq (add_halves ε)

#print axioms LocalTest.estimate
#print axioms LocalTest.limit

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
