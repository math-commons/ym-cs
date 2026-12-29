import PairMatched

/-!
# Survival for every probability law from a common nonzero coefficient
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

variable {s₁ s₂ : ℝ} {w₁ w₂ : ι → ℝ}
open Choice (Probability)
variable (h : Selected.Model l r d L φ R₀)
variable {Q₀ : Fin d → ℝ} {i : Fin d}

variable {X Y X₀ Y₀ : ℝ}

theorem common_growth [U.NeBot] (a : Matches U l p₀ w₀ w₁ w₂ D z) (y : 0 < z)
    (t : Tendsto D U (𝓝 0)) (w : Probability Q₀) : h.Physical Q₀ := by
  have v := t.mul_const (‖h.single Q₀ p₀ one_pos‖^2)
  rw [zero_mul] at v
  have b : ∀ᶠ i in U, 0 ≤ D i := by
    obtain ⟨_,u,_⟩ := a.exists
    exact u.mono fun _ x => x.2.2
  obtain ⟨i,⟨p,q⟩,k,e⟩ := ((matched h a y.le (half_pos y)).and
    (b.and (v.eventually (gt_mem_nhds (half_pos y))))).exists
  have r := q p _ w
  rw [Real.dist_eq,abs_lt] at r
  apply drop h p₀ p
  apply lt_of_mul_lt_mul_left _ k
  linarith only [e,r.1]

theorem selected_limit {q₁ : ι → Fin d → ℝ} (a : Matches U l p₀ w₀ w₁ w₂ D z)
    (y : 0 ≤ z) (w : ∀ i, Probability (q₁ i)) (t : ∀ i, 0 < w₀ i) :
    Tendsto (fun i => D i * ‖h.single (q₁ i) p₀ (t i)‖^2) U (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε k => ?_
  exact (matched h a y k).mono fun i u => u.2 (t i) _ (w i)

#print axioms common_growth
#print axioms selected_limit

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
