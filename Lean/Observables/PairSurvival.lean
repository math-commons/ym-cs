import PairLocal

/-!
# Activity already follows from a recurring lower bound at short distances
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

lemma parity_norm (p : Label) : ‖parity 2 p‖ = 1 := by
  unfold parity
  split <;> simp

lemma pair_norm_one (P : Plan m) : ‖InfiniteBox.sign P‖ = 1 := by
  simp only [InfiniteBox.sign,norm_prod,parity_norm,prod_const_one]

lemma inactive_bound (s : Scalar l r) (h : ¬ Survives l) (m : ℕ) :
    ∃ B : ℝ, ∀ P : Plan m, Valid P → ‖InfiniteBox.gram l P P‖ ≤ B := by
  have v : Elementary.Constant l := (Elementary.constant_iff s).mpr h
  let M := fun p : Fin (m+m) → Label =>
    ‖InfiniteBox.plane l ⟨p,Elementary.row (m+m)⟩‖
  refine ⟨∑ p, M p,fun P g => ?_⟩
  have a := v.equal (pair P P).labels (pair_inj (upper g) (upper g)) (Elementary.row_inj _)
  rw [InfiniteBox.gram,norm_mul,pair_norm_one,one_mul]
  exact (congrArg norm a).le.trans
    (single_le_sum (f:=M) (fun _ _ => norm_nonneg _) (mem_univ _))

theorem recurring (s : Scalar l r) (t : Tendsto D U (𝓝 0))
    (h : ∀ᶠ i in U, Valid (A i) ∧ Free.Fits (A i) c₀ ∧ 0 < D i)
    (b : ∀ᶠ i in U, D i * source l c₀ (A i) ≤ C)
    (w : 0 < z)
    (a : ∃ᶠ n in atTop, ∃ᶠ i in U, z ≤ D i * pairView l (A i) (2*n)) :
    Survives l := by
  by_contra y
  obtain ⟨B,p⟩ := inactive_bound s y m
  obtain ⟨E,e,v⟩ := fixed s c₀
  have g := e.mul_const C
  have f := t.mul_const B
  rw [zero_mul] at g f
  obtain ⟨n,j,k,u⟩ := (a.and_eventually (v.and
    (g.eventually (gt_mem_nhds (half_pos w))))).exists
  obtain ⟨i,q,o,x,r⟩ := (j.and_eventually
    (h.and (b.and (f.eventually (gt_mem_nhds (half_pos w)))))).exists
  have d := mul_le_mul_of_nonneg_left ((abs_le.mp (k.2 o.1 o.2.1)).2) o.2.2.le
  rw [mul_left_comm] at d
  have c := d.trans (mul_le_mul_of_nonneg_left x k.1)
  linarith only [q,c,mul_le_mul_of_nonneg_left (p _ o.1) o.2.2.le,u,r]

#print axioms parity_norm
#print axioms pair_norm_one
#print axioms inactive_bound
#print axioms recurring

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
