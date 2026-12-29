import FrozenFollow

/-!
# Transfer a moving local pairing to the selected continuum law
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

def Aligned (φ : Filter α) (G : α → Mesh 1) (l : ℕ) (U : α → ℕ)
    (X₀ : α → Input → ℂ) (x : StateWord) (c : ℂ) :=
  ∃ Z : α → Fin x.count → Axis → ℤ, Clover.Tracks φ G x.data Z ∧
    ∀ᶠ i in φ, With 2 (U i) (X₀ i) ∧ Writes (G i) l (X₀ i) c x.data (Z i)

lemma Aligned.within (p : Aligned φ G l U X₀ x₀ c) :
    ∀ᶠ i in φ, With 2 (U i) (X₀ i) := p.choose_spec.2.mono fun _ t => t.1

theorem Aligned.pair (p : Aligned φ G l U X₀ x₀ c) (q : Aligned φ G l U X₁ y₀ b)
    (h : Model l r n F ψ R₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (y : Choice.Converges φ (firstVolume l G) χ)
    (t : Tendsto (fun i => (G i).a * (S₀ i:ℝ)) φ (𝓝 (τ:ℝ))) :
    Tendsto (fun i => Freeze.pair (beta 1 (G i).a) l 2 (U i) (S₀ i) (X₀ i) (X₁ i)) φ
      (𝓝 (c * conj b * Choice.reflection χ (advance x₀ τ) y₀)) := by
  obtain ⟨Z,a,w⟩ := p
  obtain ⟨Z',a',w'⟩ := q
  have d := first_card h v y (advance x₀ τ) y₀ (combine_tracks v a a' t)
  rw [Choice.reflection,← mul_assoc]
  refine (d.const_mul (c * conj b * InfiniteBox.sign y₀.data)).congr' ?_
  filter_upwards [w,w',Periodic.stable_late h.scalar v] with i e k o
  obtain ⟨_,_,_,h₀⟩ := o
  rw [Freeze.pair,(e.2.faces k.2 k.1.2 _).law h₀]
  exact congrArg (_ * ·) (Periodic.frozen_translate l (G i)
    (pairPlan 2 (move x₀.data τ) y₀.data) (combine (Z i) (Z' i) (S₀ i))
    (fun d => if d = 2 then ((U i + 1:ℕ):ℤ) else 0)).symm

lemma Aligned.start (p : Aligned φ G l U X₀ x₀ c) (q : Aligned φ G l U X₁ y₀ b)
    (h : Model l r n F ψ R₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (y : Choice.Converges φ (firstVolume l G) χ) :
    Tendsto (fun i => Freeze.pair (beta 1 (G i).a) l 2 (U i) 0 (X₀ i) (X₁ i)) φ
      (𝓝 (c * conj b * Choice.reflection χ x₀ y₀)) := by
  have g := p.pair q h v y (S₀:=fun _ => 0) (τ:=0) (by simp;exact tendsto_const_nhds)
  rwa [advance_zero] at g

#print axioms Aligned.within
#print axioms Aligned.pair
#print axioms Aligned.start

end YMCS.Marked.InfiniteBox.Frozen
