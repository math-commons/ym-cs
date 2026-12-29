import PairCharge

/-!
# Upper and lower bounds uniform over all chosen vacua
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

lemma upper_response (w : Probability Q₀) (p : Label) (a : 0 < τ)
    (b : Bounds l n ε) (v : Room (siteWord p τ) n) :
    ‖h.single Q₀ p a‖^2 ≤ r * higher l n ε p τ := by
  have t := (abs_le.mp (b.2 (site_valid p a) v)).1
  rw [selected_average h w]
  calc
    _ ≤ ∑ i, (r*h.S.weight i)*component h p a i :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (weight_ratio h w i) (component_nn ..)
    _ = r*‖InfiniteBox.gram l (siteWord p τ) (siteWord p τ)‖ := by
      rw [← first_moment h p a,mul_sum]
      exact sum_congr rfl fun _ _ => mul_assoc ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold higher;linarith only [t]) (Nat.cast_nonneg _)

theorem lower_response (w : Probability Q₀) (p : Label) (a : 0 < τ)
    (t : Ready l E n ε) (v : Room (layout p τ s₁ s₂) (2*n)) (b : 0 ≤ u) (i : 0 ≤ C)
    (k : allowance l r n u (E n) ε C p τ s₁ s₂ < 3*u^4 - 4*u^3*K) :
    K < C*‖h.single Q₀ p a‖^2 := by
  by_contra! y
  have f := (control h w p a t v b i).trans_lt k
  have j := mul_le_mul_of_nonneg_left y (show 0 ≤ 4*u^3 by positivity)
  unfold remainder at f
  linarith only [j,f,show 0 ≤ (C*‖h.single Q₀ p a‖^2)^4 by positivity]

lemma selected_physical (a : CommonTime.Active (h.flow Q₀)) : h.Physical Q₀ := by
  have z : CommonTime.Active L := by
    obtain ⟨x,b,c⟩ := a
    exact ⟨x.val,(h.excited x).mp b,fun e => c (Subtype.ext e)⟩
  have s := (excitation L h.theory.products h.theory.shifts).mp z
  exact ⟨a,Mass.gap_pos h.scalar s,h.lower a s,(h.best a).2.1,(h.best a).2.2,h.minimum a,
    ⟨fun b => (h.same s).mp ⟨a,b⟩,fun d => ((h.same s).mpr d).2⟩,
    fun _ i => ⟨(h.zero i).mpr a,fun _ d => h.multiples a i d⟩⟩

#print axioms upper_response
#print axioms lower_response
#print axioms selected_physical

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
