import PairMoments

/-!
# Every choice of weights averages the same component responses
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

open Space (axis)
open Multiples (profile merge)
open FourStrip (Rel)
open scoped NNReal
variable {e : Fin q ≃ T × Fin m}

variable [CompleteSpace V]
variable {B : ℕ → ℝ} {w₀ : ι → ℝ}

open FourStrip (stack)
variable {i₀ j₀ : Axis} {P₀ : Plan q}

variable {R₀ : V →L[ℂ] V →L[ℂ] V}

open Choice (Probability)
variable (h : Selected.Model l r d L φ R₀)
variable {Q₀ : Fin d → ℝ} {i : Fin d}

theorem selected_average (w : Probability Q₀) (p : Label) (a : 0 < τ) :
    ‖h.single Q₀ p a‖^2 = ∑ i, Q₀ i * component h p a i := by
  let x := φ (probe p a)
  have v := h.pair w x x
  rw [inner_self_eq_norm_sq_to_K,Choice.density_inner] at v
  simp_rw [Choice.integral_vec h.scalar h.theory h.rep,h.S.square h.scalar h.theory h.rep] at v
  apply Complex.ofReal_injective
  simp only [component,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow]
  simpa only [RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_pow] using! v

include h in
lemma rank_pos : 0 < (r:ℝ) := by
  obtain ⟨_,_,_,_,_,p,b,_⟩ := h.scalar
  exact Nat.cast_pos.mpr (p.trans_le b)

lemma weight_ratio (w : Probability Q₀) (i : Fin d) :
    Q₀ i ≤ r*h.S.weight i := by
  have y := (div_le_iff₀ (rank_pos h)).mp (h.S.ceiling h.scalar h.theory h.rep i)
  rw [mul_comm] at y
  exact ((single_le_sum (fun j _ => w.1 j) (mem_univ i)).trans_eq w.2).trans y

#print axioms selected_average
#print axioms rank_pos
#print axioms weight_ratio

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
