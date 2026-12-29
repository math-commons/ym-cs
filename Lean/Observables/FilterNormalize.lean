import FilterColumn

/-!
# Normalize a column by its thermal multiplicity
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

lemma sampled_scale (v : Sampled S (fun i => (k:ℝ)*q i) R i₀) :
    Certified k i₀ q (reflectAt S R) := by
  unfold Sampled marginal joint at v
  unfold Certified Quantize.rate marginal joint
  simpa only [Complex.ofReal_mul,mul_sum,mul_assoc] using v

lemma base_count (A : Fin d → ℝ≥0) (u : x₁ ∈ bases A) :
    0 < multiplicity A x₁ := by
  obtain ⟨i,_,v⟩ := mem_image.mp (mem_erase.mp u).2
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,v⟩⟩

theorem normalized_column (f : Family V G l L d σ A₀) (e : Amplitudes V G L h A₀ C₀)
    (x : x₁ ∈ bases A₀) :
    ∃ q, Probability q ∧ column C₀ x₁ = (fun i => (multiplicity A₀ x₁:ℝ)*q i) ∧
      ∀ {m : ℕ} (R : Fin m → StateWord) (i₀ : Fin m), Octant R → R i₀ = empty →
        Certified (multiplicity A₀ x₁) i₀ q (reflectAt h.S R) := by
  let k : ℝ := multiplicity A₀ x₁
  let q := fun i => C₀ i x₁/k
  have u : 0 < k := by unfold k;exact_mod_cast base_count A₀ x
  have b : column C₀ x₁ = fun i => k*q i :=
    funext fun i => (mul_div_cancel₀ _ u.ne').symm
  refine ⟨q,⟨fun i => div_nonneg (e.nn i _ x) u.le,?_⟩,b,?_⟩
  · unfold q
    rw [← sum_div,e.columns f _ x,div_self u.ne']
  intro m R i₀ p z
  apply sampled_scale
  rw [← b]
  exact sample_column f e x p z

#print axioms sampled_scale
#print axioms base_count
#print axioms normalized_column

end YMCS.Marked.InfiniteBox.Frozen
