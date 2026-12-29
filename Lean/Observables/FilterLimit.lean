import FilterAmplitude

/-!
# One column of the sector allocation as a limit of compatible Gram tables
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


open Corner.Circuit (Setting InRange boxes coupling lengthens)
variable {L J T M U₀ U₁ : α → ℕ} {d : ℕ} {σ : ℝ} {o e : Axis}

open Periodic (regulator)
open Corner.Circuit (resize physicalAt)
variable {X₂ Y₂ T₂ : α → ℕ}

open Space (travel flat axis)
open Corner.Clover (negateAxis pair_separate)
open Corner.Circuit (Short Source turned Inputs)
open Cyclic
open Corner.Clover (mirrorPlan)
variable {H₀ : ℝ}
open Circuit (stepAt)
variable {P₂ : α → ℕ}
variable {p₀ n₀ : ℕ}

open Quantize (Pairs Table)
open CrossTrace (Grid)
open Corner.FrozenRank (crossed)
variable {L₀ : Fin m → Input → ℂ} {L₁ : α → Fin m → Input → ℂ}

open Corner.Clover (Family Spot Amplitudes Allocation ComparableMeshes)
open Five.Exterior.Counts.Crossover (Peer Scale bases bases_pos series curve volumeAt multiplicity)
open Corner.FrozenRank (Mask signal priceAt FitsAll)
variable {A₀ : Fin d → ℝ≥0} {C₀ : Fin n → ℝ → ℝ} {z₀ x₁ : ℝ}
variable {Δ : Type} [Fintype Δ] {P₀ : Mask Δ}
open Quantize (Fits)

def panels (G : α → Mesh 1) (l : ℕ) (J U : α → ℕ) (L₁ : α → Fin m → Input → ℂ)
    (P : Mask Δ) (i : α) :=
  P.filters (coupling G i) l (J i) (U i) (L₁ i)

lemma filtered_front (s : Square V G L J l d σ z₀) (f : Family V G l L d σ A₀)
    (e : Amplitudes V G L h A₀ C₀) (v : Supplied (↑V) G l U L₁ R)
    (p : P₀.Valid (2*(Circuit.spanSize d+1))) (a : P₀.Picks (bases A₀) x₁ z₀)
    (y : x₁ ∈ bases A₀) (i j : Fin m) :
    Tendsto (fun u => (panels G l J U L₁ P₀ u).1 i j) (↑V)
      (𝓝 (marginal (column C₀ x₁) (reflectAt h.S R) i j)) := by
  rw [← a.sq.sq.single y (fun x => marginal (column C₀ x) (reflectAt h.S R) i j)]
  simp only [panels,Mask.filters]
  apply P₀.sq.sq.pass
  intro b
  exact front_signal s f e v (lt_of_le_of_lt (Nat.zero_le _)
    ((p.longer b.1).trans_le (Nat.le_add_right _ _))) i j

lemma filtered_rear (s : Square V G L J l d σ z₀) (f : Family V G l L d σ A₀)
    (e : Amplitudes V G L h A₀ C₀) (v : Supplied (↑V) G l U L₁ R)
    (p : P₀.Valid (2*(Circuit.spanSize d+1))) (a : P₀.Picks (bases A₀) x₁ z₀)
    (y : x₁ ∈ bases A₀) (i j : Fin m) :
    Tendsto (fun u => (panels G l J U L₁ P₀ u).2.1 i j) (↑V)
      (𝓝 (marginal (column C₀ x₁) (reflectAt h.S R) j i)) := by
  rw [← a.sq.single y (fun x => marginal (column C₀ x) (reflectAt h.S R) j i)]
  simp only [panels,Mask.filters]
  apply P₀.sq.pass
  intro b
  exact front_signal s f e v (lt_of_le_of_lt (Nat.zero_le _) (p.longer b)) j i

lemma filtered_joint (s : Square V G L J l d σ z₀) (f : Family V G l L d σ A₀)
    (e : Amplitudes V G L h A₀ C₀) (v : Supplied (↑V) G l U L₁ R)
    (p : P₀.Valid (2*(Circuit.spanSize d+1))) (a : P₀.Picks (bases A₀) x₁ z₀)
    (y : x₁ ∈ bases A₀) (i j : Pairs m) :
    Tendsto (fun u => (panels G l J U L₁ P₀ u).2.2 i j) (↑V)
      (𝓝 (joint (column C₀ x₁) (reflectAt h.S R) i j)) := by
  rw [← a.sq.sq.pair a.sq y (fun x => joint (column C₀ x) (reflectAt h.S R) i j)]
  simp only [panels,Mask.filters]
  apply P₀.sq.sq.pass
  intro b
  apply P₀.sq.pass
  intro c
  have k := p.longer c
  exact joint_signal s f e v (by omega) (by omega) (p.compare b c) i j

#print axioms filtered_front
#print axioms filtered_rear
#print axioms filtered_joint

end YMCS.Marked.InfiniteBox.Frozen
