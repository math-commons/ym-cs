import FilterSignal

/-!
# All powers measured at one square with known volume ratios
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

structure Square (V : Ultrafilter α) (G : α → Mesh 1) (L J : α → ℕ)
    (l d : ℕ) (σ : ℝ) (z : ℝ) : Prop where
  setting : Setting V G L l d σ
  side : InRange (↑V) L J
  wide : ∀ᶠ i in (V:Filter α), 4*L i ≤ J i
  pos : 0 < z
  periods : ∀ p, 0 < p → Peer (↑V) G (boxes G J J (stepAt J p)) L (z * p)

lemma square_volume (x : 2 ≤ k) (p : 0 < j) (w : Mesh 1) :
    volumeAt (resize w k k (j*k)) = volumeAt (resize w k k k)*j := by
  obtain ⟨a,b,c⟩ := Circuit.resize_count w x x (x.trans (Nat.le_mul_of_pos_left _ p))
  obtain ⟨u,v,t⟩ := Circuit.resize_count w x x x
  simp only [volumeAt,a,b,c,u,v,t,Nat.cast_mul]
  ring

theorem square_of_family (f : Family V G l L d σ A₀) :
    ∃ J z, Square V G L J l d σ z := by
  have g : Setting V G L l d σ := ⟨f.domain,f.scale.spacing,f.scale.diverge⟩
  let J := stepAt L 4
  have x : InRange (↑V) L J := InRange.fixed _ _ (by decide : 2 ≤ 4)
  have b : ComparableMeshes (↑V) G (boxes G J J J) L :=
    ⟨f.scale,g.scale x x x,.of_forall fun _ => rfl⟩
  obtain ⟨z,q⟩ := b.peer
  refine ⟨J,z,g,x,.of_forall fun _ => le_rfl,(f.limits _ _ q).1,fun p u =>
    ⟨g.scale x x (x.multiply u),.of_forall fun _ => rfl,?_⟩⟩
  refine (q.2.2.mul_const (p:ℝ)).congr' ?_
  filter_upwards [x.thick g.wide] with i v
  unfold boxes stepAt
  rw [square_volume v u,div_mul_eq_mul_div]

lemma Square.read (s : Square V G L J l d σ z₀) (f : Family V G l L d σ A₀)
    (h : Model l r n F ψ R₀) (p : 0 < p₀) :
    ∃ q, Spot V G L h (z₀*p₀) q ∧
      Choice.Converges (↑V) (regulator l (boxes G J J (stepAt J p₀))) (mixture h.S q) ∧
      Tendsto (fun i => priceAt (coupling G i) l (J i) (p₀*J i))
        (↑V) (𝓝 (curve A₀ (z₀*p₀))) := by
  obtain ⟨q,b,u⟩ := f.law h (s.periods p₀ p)
  exact ⟨q,b,u,s.setting.change s.side s.side (s.side.multiply p) (f.limits _ _ (s.periods p₀ p)).2⟩

#print axioms square_volume
#print axioms square_of_family
#print axioms Square.read

end YMCS.Marked.InfiniteBox.Frozen
