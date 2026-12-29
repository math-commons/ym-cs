import EnergyShuffle

/-!
# The spacelike cluster limit of a pair of independently shifted product words
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate NNReal
namespace YMCS.Marked.InfiniteBox.Doubling

variable {K M : Table} {i j a b p q n l r : ℕ} {c C B μ : ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {h k : ι → ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : CommonTime.Flow E} {φ : StateWord → E} {s t : ℝ≥0} {x y : E}

open Torus
open ThermalBound (Scalar)
open Space Half
open CommonTime (excited invariant Gap)
variable {m : ℕ} {P Q : Plan m} {w : StateWord} {L d e f g : ℝ}
variable {U : Period → E →L[ℂ] E}

lemma cuts_eq (l : ℕ) (P : Plan m) (L x y u v δ B : ℝ)
    (z : Function.Injective (timeCut P L x y u v δ).pos) :
    plane l (timeCut P L x y u v δ) = plane l (spaceCut P L x y u v δ B) := by
  have f : Function.Injective (shift (spaceCut P L x y u v δ B) (clock (y+δ+B))).pos := by
    intro i j
    obtain ⟨a,rfl⟩ := (shuffle m).surjective i
    obtain ⟨b,rfl⟩ := (shuffle m).surjective j
    rw [← positions,← positions]
    exact fun e => congrArg (shuffle m) (z e)
  have q : Function.Injective (spaceCut P L x y u v δ B).pos :=
    fun _ _ e => f (congrArg (· + clock (y+δ+B)) e)
  rw [plane_translate l q (clock (y+δ+B))]
  exact Elementary.reorder l z f (shuffle m) (labels P L x y u v δ B) (positions P L x y u v δ B)

lemma connect (g : Theory l A φ) (h : Apart w.data L) (a : Room w.data B)
    (s t u v δ : ℝ≥0) :
    ⟪φ (word w L u v),A.T δ (φ (word w L s t))⟫_ℂ =
      Space.corr l (block w a (s+δ+u)).data (reflect (block w a (t+δ+v)).data)
        (offset L u t δ B) := by
  rw [copy_kernel g w h]
  have e := pair_inj ((copy_upper w.upper h s t).move_upper _ δ.2) (copy_upper w.upper h u v)
  exact cuts_eq l w.data L s t u v δ B e

variable [CompleteSpace E]

theorem connection (p : Scalar l r) (a : Action φ U) (g : Theory l A φ)
    (o : 0 < μ) (z : Gap A μ) (q : Room w.data B)
    (s t u v δ : ℝ≥0) :
    Tendsto (fun L => ⟪φ (word w L u v),A.T δ (φ (word w L s t))⟫_ℂ)
      atTop (𝓝 ⟪vacuumPart A (φ (block w q (t+δ+v))),vacuumPart A (φ (block w q (s+δ+u)))⟫_ℂ) := by
  have e : Tendsto (fun L => offset L u t δ B 0) atTop atTop := by
    simp only [offset,Pi.add_apply,axis,clock,show (0:Axis) ≠ 2 by decide,↓reduceIte,add_zero]
    exact tendsto_id
  exact (offset_limit p a g o z _ _ (sign_block q _) (fun L => offset L u t δ B) e).congr'
    ((apart w.data).mono fun _ h => (connect g h q s t u v δ).symm)

theorem entry_limit (p : Scalar l r) (a : Action φ U) (g : Theory l A φ)
    (o : 0 < μ) (z : Gap A μ) (q : Room w.data B)
    (s : ℝ≥0) {s₁ s₂ t₁ t₂ δ : ℝ≥0}
    (i₁ : s₁+δ+t₁ = i • s) (i₂ : s₂+δ+t₂ = j • s) :
    Tendsto (fun L => (⟪φ (word w L t₁ t₂),A.T δ (φ (word w L s₁ s₂))⟫_ℂ).re)
      atTop (𝓝 (gram (vectors A φ q s) i j)) := by
  have e := connection p a g o z q s₁ s₂ t₁ t₂ δ
  rw [i₁,i₂] at e
  exact (Complex.continuous_re.tendsto _).comp e

#print axioms cuts_eq
#print axioms connect
#print axioms connection
#print axioms entry_limit

end YMCS.Marked.InfiniteBox.Doubling
