import FrozenCross

/-!
# The two marginals and joint stationary table of the selected law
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

def marginal (q : Fin n → ℝ) (M : Fin n → Grid m) : Grid m :=
  fun i j => ∑ p, (q p:ℂ) * M p i j

def joint (q : Fin n → ℝ) (M : Fin n → Grid m) : Table m :=
  fun i j => ∑ p, (q p:ℂ) * (conj (M p j.1 j.2) * M p i.1 i.2)

def Certified (k : ℕ) (i₀ : Fin m) (q : Fin n → ℝ) (M : Fin n → Grid m) :=
  Quantize.Fits i₀ (Quantize.rate k (marginal q M)) (Quantize.rate k (fun i j => marginal q M j i))
    (Quantize.rate k (joint q M))

def reflectAt (S : Sectors F ψ R₀ n) (R : Fin m → StateWord) : Fin n → Grid m :=
  fun p i j => reflection (character S p) (R i) (R j)

lemma reflect_sum (h : Model l r n F ψ R₀) (q : Fin n → ℝ) (R : Fin m → StateWord)
    (i j : Fin m) : marginal q (reflectAt h.S R) i j =
      reflection (mixture h.S q) (R i) (R j) := by
  simp only [marginal,reflectAt,reflection,Choice.mixture,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

lemma reflect_joint (h : Model l r n F ψ R₀) (q : Fin n → ℝ) (R : Fin m → StateWord)
    (a : ∀ i, Inside (R i).data (fun _ => H)) (i j : Pairs m) :
    joint q (reflectAt h.S R) i j =
      InfiniteBox.sign (R i.2).data * conj (InfiniteBox.sign (R j.2).data) *
        h.limit q (together (R i.1) (a i.2)) (together (R j.1) (a j.2)) := by
  rw [joint,Selected.Model.limit,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  simp only [reflectAt]
  rw [← together_value h p (R j.1) (a j.2),← together_value h p (R i.1) (a i.2),
    map_mul]
  ring

lemma Certified.limit [φ.NeBot] {M' : α → Fin n → Grid m}
    (d : ∀ p i j, Tendsto (fun t => M' t p i j) φ (𝓝 (M p i j)))
    (v : ∀ᶠ t in φ, Certified k i₀ q (M' t)) : Certified k i₀ q M := by
  have b (i j) : Tendsto (fun t => Quantize.rate k (marginal q (M' t)) i j) φ
      (𝓝 (Quantize.rate k (marginal q M) i j)) :=
    (tendsto_finsetSum _ fun p _ => (d p i j).const_mul (q p:ℂ)).const_mul _
  refine Quantize.Fits.limit (P':=fun t => Quantize.rate k (marginal q (M' t)))
    (Q':=fun t => Quantize.rate k (fun i j => marginal q (M' t) j i))
    (D':=fun t => Quantize.rate k (joint q (M' t))) b (fun i j => b j i) ?_ v
  intro i j
  exact (tendsto_finsetSum _ fun p _ =>
    ((((continuous_star.tendsto _).comp (d p j.1 j.2)).mul (d p i.1 i.2)).const_mul
      (q p:ℂ))).const_mul _

#print axioms reflect_sum
#print axioms reflect_joint
#print axioms Certified.limit

end YMCS.Marked.InfiniteBox.Frozen
