import FilterLimit

/-!
# An exact positive Gram certificate at each distinct positive rate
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

def Sampled (S : Sectors F ψ R₀ n) (c : Fin n → ℝ) (R : Fin m → StateWord) (i₀ : Fin m) :=
  Quantize.Fits i₀ (marginal c (reflectAt S R)) (fun i j => marginal c (reflectAt S R) j i)
    (joint c (reflectAt S R))

theorem filtered_column (s : Square V G L J l d σ z₀) (f : Family V G l L d σ A₀)
    (e : Amplitudes V G L h A₀ C₀) (v : Supplied (↑V) G l U L₁ R)
    (p : P₀.Valid (2*(Circuit.spanSize d+1))) (a : P₀.Picks (bases A₀) x₁ z₀)
    (y : x₁ ∈ bases A₀) (i₀ : Fin m)
    (b : ∀ᶠ i in (V:Filter α), L₁ i i₀ = fun _ => 1) :
    Sampled h.S (column C₀ x₁) R i₀ := by
  refine Quantize.Fits.limit (P':=fun i => (panels G l J U L₁ P₀ i).1)
    (Q':=fun i => (panels G l J U L₁ P₀ i).2.1)
    (D':=fun i => (panels G l J U L₁ P₀ i).2.2)
    (filtered_front s f e v p a y) (filtered_rear s f e v p a y)
    (filtered_joint s f e v p a y) ?_
  obtain ⟨_,w,t⟩ := v
  have g := eventually_all.mpr (fun j => (t j).2.within 2)
  filter_upwards [b,s.wide,s.setting.wide.above (short_of_tracks w),g] with i u k v₀ y₀
  have q : Freeze.Charted 2 (U i) (L₁ i) := ⟨fun j => (y₀ j).1,fun j => (y₀ j).2⟩
  exact Mask.priced p (Circuit.coupling_pos G i).le l q u (by omega : 2*(U i+1) < J i)

theorem sample_column (f : Family V G l L d σ A₀) (e : Amplitudes V G L h A₀ C₀)
    (x : x₁ ∈ bases A₀) (t : Octant R) (b : R i₀ = empty) :
    Sampled h.S (column C₀ x₁) R i₀ := by
  obtain ⟨J,z,s⟩ := square_of_family f
  obtain ⟨_,_,P,p,a⟩ := Mask.pick (2*(Circuit.spanSize d+1)) (bases_pos A₀) x s.pos
  obtain ⟨H,w,u,y⟩ := t.probes s.setting.fine l
  let W := fun i j => probe (G i) l (R j)
  have v : Supplied (↑V) G l (Discrete.initial G H) W R :=
    ⟨H,Discrete.half_tracks s.setting.fine w,fun j => ⟨u j,y j⟩⟩
  exact filtered_column s f e v p a x i₀ (.of_forall fun _ => by simp only [W,b,probe_blank])

#print axioms filtered_column
#print axioms sample_column

end YMCS.Marked.InfiniteBox.Frozen
