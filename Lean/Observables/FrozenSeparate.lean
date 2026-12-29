import FrozenLaw

/-!
# Separate finitely many real vectors with bounded nonnegative integer coefficients
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical ComplexOrder NNReal InnerProductSpace
namespace YMCS.Marked.InfiniteBox.Frozen
open Torus Torus.Bridge Torus.Rigid
open Discrete
open Corner.Clover (Growing Tracks recordAt)
open Choice (Converges mixture Probability Tests sumAt character)
open Selected (Model)
open Multiples (Sectors)
variable {α β : Type} {φ : Filter α} {η : α → Filter β} {G : α → Mesh 1}
variable {r s n m l : ℕ} {a : Plan m} {D : Period} {u : Period}
variable {O : α → Observation 1 m} {Y : α → Locations m} {D₀ : α → Period}
variable {p : Fin m → Label} {ξ : Locations m}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {h : Model l r n F ψ R₀} {S : Sectors F ψ R₀ n} {q : Fin n → ℝ}
variable {A : α → StateWord → ℂ} {C : β → StateWord → ℂ} {f : α → ℂ} {g : β → ℂ}
variable {V : Ultrafilter α} {W : Ultrafilter β}
variable {χ : StateWord → ℂ} {x : StateWord} {R : Fin m → StateWord}


open Corner
open Corner.Clover (pairPlan reverseTick endView mirrorField signAt)
open Corner.Freeze (With Supported push face back law remoteValue)
open Five.Exterior.Counts (Thermodynamic)
open Five.Exterior.Slab.AlongTime.Pressure (retile)
open Torus.Bridge.Chart (dim Input input)
open Multiples (cardPair)
open Choice (reflection)
variable {w : Mesh 1} {μ : ℝ} {k j t : ℕ} {c b : ℂ} {N : Shape}
variable {Z : Fin m → Axis → ℤ} {Z₀ : α → Fin m → Axis → ℤ}
variable {a' : Plan n} {Z' : Fin n → Axis → ℤ}
variable {f₀ g₀ : Input → ℂ}

open Half XJ XJ.Match XJ.Match.Cross.Gram.Board
variable {x₀ y₀ : StateWord}

variable {Z₂ : α → Fin n → Axis → ℤ} {S₀ : α → ℕ} {H : ℝ} {τ : ℝ≥0}
variable {X₀ X₁ : α → Input → ℂ} {U : α → ℕ}
open Periodic (firstVolume frozenValue)

open Corner.Clover (listBatch Batch)
variable {i₀ : Fin m} {B : Batch (Fin m)} {X : B.Sites}

open Quantize (Fits Pairs Table rate)
open CrossTrace (Grid)
variable {M : Fin n → Grid m} {k₀ : ℕ}

open Space (travel vacuumPart)
open Selected (point point_prob)
open Choice (valueIn)

variable {Z₃ : Fin n → Fin m → ℂ}

open Quantize (tensorRows pull keep)
open FourStrip (contract)
variable {ι κ : Type} [Fintype ι] {V₁ : κ → ι → ℂ} {Z₄ : Fin n → ι → ℂ}
variable {V₂ : Fin s → Fin m → ℂ} {t₀ : Fin s}

variable {J : Type} [Fintype J]

lemma avoid (a b : J → ℝ) :
    ∃ k : ℕ, k ≤ Fintype.card J ∧ ∀ j, a j ≠ 0 → (k:ℝ) * a j + b j ≠ 0 := by
  by_contra! h
  have z (u : Fin (Fintype.card J + 1)) := h u.val (Nat.le_of_lt_succ u.isLt)
  choose f v d using z
  have g : Function.Injective f := by
    intro i j p
    have t := d i
    rw [p] at t
    have e := mul_right_cancel₀ (v j) (add_right_cancel (t.trans (d j).symm))
    exact Fin.ext (Nat.cast_injective (R:=ℝ) e)
  have y := Fintype.card_le_of_injective _ g
  simp at y

omit [Fintype ι] in
lemma avoid_all (a : J → ι → ℝ) (s : Finset ι) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ Fintype.card J) ∧
      ∀ j, (∃ i ∈ s, a j i ≠ 0) → ∑ i ∈ s, (c i:ℝ) * a j i ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,fun _ => Nat.zero_le _,by simp⟩
  | @insert i s h ih =>
    obtain ⟨c,b,e⟩ := ih
    obtain ⟨k,z,y⟩ := avoid (fun j => a j i) (fun j => ∑ p ∈ s, (c p:ℝ) * a j p)
    let m := fun u => if u = i then k else c u
    refine ⟨m,fun u => ?_,fun j p => ?_⟩
    · unfold m
      split
      · exact z
      exact b _
    have t : (∑ u ∈ s, (m u:ℝ) * a j u) = ∑ u ∈ s, (c u:ℝ) * a j u := by
      exact sum_congr rfl fun u v => by
        have n : u ≠ i := fun f => h (f ▸ v)
        simp [m,n]
    rw [sum_insert h,t,show m i = k from if_pos rfl]
    by_cases x : a j i = 0
    · rw [x,mul_zero,zero_add]
      obtain ⟨u,v,w⟩ := p
      exact e j ⟨u,(mem_insert.mp v).resolve_left (fun f => w (f.symm ▸ x)),w⟩
    exact y j x

def weighted (c : ι → ℕ) (v : ι → ℝ) := ∑ i, (c i:ℝ) * v i

theorem separate (a : J → ι → ℝ) (v : Function.Injective a) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ (Fintype.card J)^2) ∧
      Function.Injective (fun j => weighted c (a j)) := by
  obtain ⟨c,b,e⟩ := avoid_all (fun p : J × J => fun i => a p.1 i - a p.2 i) univ
  refine ⟨c,by simpa only [Fintype.card_prod,sq] using b,?_⟩
  intro j k h
  apply v
  funext i
  by_contra g
  have t := e (j,k) ⟨i,mem_univ _,sub_ne_zero.mpr g⟩
  apply t
  simp only [mul_sub,sum_sub_distrib]
  exact sub_eq_zero.mpr h

#print axioms avoid
#print axioms avoid_all
#print axioms separate

end YMCS.Marked.InfiniteBox.Frozen
