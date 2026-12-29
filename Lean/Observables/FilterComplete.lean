import FilterInteger

/-!
# Recover the invisible zero-rate entries by subtraction at the least rank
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
open Corner.Clover (levels zero_absent)
open Five.Exterior.Counts.Crossover (Least)

lemma subtract_integer {S : Finset ℝ} {c : ℝ → ℝ} {t : ℕ}
    (z : 0 ∉ S) (a : 0 ≤ c 0) (e : ∑ x ∈ insert 0 S, c x = (t:ℝ))
    (p : ∀ x ∈ S, ∃ j : ℕ, (j:ℝ) = c x) : ∃ j : ℕ, (j:ℝ) = c 0 := by
  have q : ∃ k : ℕ, (k:ℝ) = ∑ x ∈ S, c x := by
    let v := fun x => if h : x ∈ S then (p x h).choose else 0
    refine ⟨∑ x ∈ S, v x,?_⟩
    rw [Nat.cast_sum]
    exact sum_congr rfl fun x h => by simp only [v,dif_pos h];exact (p x h).choose_spec
  obtain ⟨k,w⟩ := q
  rw [sum_insert z,← w] at e
  have u : k ≤ t := Nat.cast_le (α:=ℝ) |>.mp (by linarith)
  exact ⟨t-k,by rw [Nat.cast_sub u];linarith⟩

theorem integer_table (f : Family V G l L d σ A₀) (e : Allocation V G h A₀ k q C₀)
    (w : Least l d) (i : Fin n) (x : ℝ) (a : x ∈ levels A₀) :
    ∃ j : ℕ, (j:ℝ) = C₀ i x := by
  have p (x) (b : x ∈ bases A₀) := integer_column f (e.accounts L f.scale) b i
  rcases mem_insert.mp a with rfl|b
  · obtain ⟨m,_,y⟩ := Quantized.sharp_partition w h.theory h.rep h.S
    have z := e.rows i
    have u : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr f.domain.rank.ne'
    rw [(y i).2,mul_div_cancel₀ _ u] at z
    exact subtract_integer (zero_absent _) (e.nn _ _ (mem_insert_self ..)) z p
  exact p _ b

#print axioms subtract_integer
#print axioms integer_table

end YMCS.Marked.InfiniteBox.Frozen
