import FusionPoint

/-!
# Arbitrarily small transfer norms on excited unit vectors from the two readings
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion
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
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}

variable {F G : Field N → ℂ} {β : ℝ} {k : ℤ}
variable {ι : Type} {U : Filter ι} {A : ι → Plan m} {D : ι → ℝ}

open Elementary
open scoped NNReal
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {φ : StateWord → V} {L : CommonTime.Flow V}
variable {label : Label} {τ : ℝ} {s : ℝ≥0} {g : Period} {z : ℂ}
variable {time : ι → ℝ} {center : ι → Period}

def Aligned (A : ι → Plan 2) (p : Label) (U : Filter ι) :=
  ∀ᶠ i in U, ∃ t : ℝ, 0 < t ∧ ∃ b, A i = normalPair p t b

lemma large_points [U.NeBot] {W : ι → Plan 2} (h : Local U l n W D z)
    (b : Aligned W label U) (g : Theory l L φ) (u : Scalar l r) (o : 0 < n) (B : ℝ) :
    ∃ t : ℝ, ∃ a : 0 < t, B < ‖state φ label a‖ := by
  obtain ⟨i,⟨t,a,x,e⟩,v⟩ := (b.and ((h.diverges u o).eventually (eventually_gt_atTop (B^2)))).exists
  rw [e,point_norm g label a] at v
  exact ⟨t,a,lt_of_not_ge fun y => v.not_ge (pow_le_pow_left₀ (norm_nonneg _) y 2)⟩

lemma small_vector {x : V} (h : CommonTime.excited L x) (a : 0 < ε)
    (b : ‖L.T s x‖ < ‖x‖*ε) :
    ∃ y, CommonTime.excited L y ∧ ‖y‖ = 1 ∧ ‖L.T s y‖ < ε := by
  have p := pos_of_mul_pos_left ((norm_nonneg _).trans_lt b) a.le
  refine ⟨(‖x‖:ℂ)⁻¹ • x,?_,?_,?_⟩
  · intro y u
    rw [inner_smul_right,h y u,mul_zero]
  · rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,inv_mul_cancel₀ p.ne']
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,
    inv_mul_lt_iff₀ p]
  exact b

theorem Local.high [U.NeBot] {W : ι → Plan 2} (h : Local U l n W D z)
    (b : Aligned W label U) (g : Theory l L φ) (u : Scalar l r) (o : 0 < n) : High L := by
  intro t v ε e
  let A := ‖state φ label (show 0 < ((1:ℝ≥0):ℝ) from one_pos)‖
  let B := 2 * ‖state φ label (show 0 < (t:ℝ) from v)‖
  obtain ⟨τ,a,y⟩ := large_points h b g u o (A+B/ε)
  refine small_vector (CommonTime.delta_excited L (state φ label a)) e ?_
  have i : ‖L.T 1 (state φ label a)‖ ≤ A := after g label a one_pos
  have d := norm_sub_norm_le (state φ label a) (L.T 1 (state φ label a))
  have w : B/ε < ‖CommonTime.delta L (state φ label a)‖ := by
    unfold CommonTime.delta
    linarith only [i,d,y]
  exact (after_delta g label a v).trans_lt ((div_lt_iff₀ e).mp w)

#print axioms large_points
#print axioms small_vector
#print axioms Local.high

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion
