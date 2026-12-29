import PairComponent

/-!
# Identifying the reference mean and the fourth moment of sector responses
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

lemma first_moment (p : Label) (a : 0 < τ) :
    ∑ i, h.S.weight i * component h p a i =
      ‖InfiniteBox.gram l (siteWord p τ) (siteWord p τ)‖ := by
  have t := field_mean h.theory p a
  rw [field,Multiples.coord h.theory] at t
  have y := congrArg Complex.re t
  rw [Crossing.self_real,Complex.ofReal_re] at y
  rw [← y,← h.S.parseval h.scalar h.theory h.rep]
  exact sum_congr rfl fun i _ => mul_div_cancel₀ _ (h.S.weight_pos i).ne'

lemma layout_mean (p : Label) (a : 0 < τ) (s₁ s₂ : ℝ) :
    ∑ i, h.S.weight i * component h p a i =
      ‖InfiniteBox.gram l (layout p τ s₁ s₂) (layout p τ s₁ s₂)‖ := by
  have e : pair (layout p τ s₁ s₂) (layout p τ s₁ s₂) =
      shift (Elementary.upright p τ) ![s₁,s₂,0] := by
    unfold layout Elementary.upright pair shift
    congr 1
    funext i j
    induction i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,Function.comp_apply] <;>
      fin_cases j <;> simp [atom,clock,negateTime]
  have b := Elementary.atom_upper p (u:=clock τ) a
  rw [first_moment h p a,InfiniteBox.gram,InfiniteBox.gram,norm_mul,norm_mul,pair_norm_one,
    pair_norm_one,site_shift,e,← plane_translate l (P:=Elementary.upright p τ) (pair_inj b b),
    ← plane_translate l (P:=Elementary.upright p τ) (pair_inj b b)]

lemma second_moment (p : Label) (a : 0 < τ) :
    ∑ i, h.S.weight i * component h p a i ^ 2 = ‖field L φ p a‖^2 := by
  rw [← h.S.parseval h.scalar h.theory h.rep]
  refine sum_congr rfl fun i _ => ?_
  rw [component_proj h p a i,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,mul_comm]
  rfl

lemma fourth_moment (p : Label) (a : 0 < τ) :
    ∑ i, h.S.weight i * component h p a i ^ 4 =
      ‖R₀ (field L φ p a) (field L φ p a)‖^2 := by
  rw [← h.S.parseval h.scalar h.theory h.rep]
  refine sum_congr rfl fun i _ => ?_
  rw [component_sq h p a i,norm_smul,mul_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs,← pow_mul,mul_comm]
  rfl

theorem components_bound (u : Stable l E n) (p : Label) (a : 0 < τ)
    (v : Room (layout p τ s₁ s₂) (2*n)) :
    ∑ i, h.S.weight i * component h p a i ^ 4 ≤
      (exp (12*E n)*cap l (layout p τ s₁ s₂) (2*n))^4 := by
  rw [fourth_moment]
  exact fourth_cap u h.scalar h.theory h.rep p a (v.2 0 0).1 (v.2 0 1).1 v

#print axioms first_moment
#print axioms layout_mean
#print axioms second_moment
#print axioms fourth_moment
#print axioms components_bound

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight
