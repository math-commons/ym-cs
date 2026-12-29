import CircuitOrient

/-!
# Signed local pair limit at arbitrary bounded spatial and temporal offsets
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

theorem joint_card (h : Model l r n F ψ R₀) (v : Growing φ G)
    (y : Choice.Converges φ (regulator l G) χ) (x₀ y₀ : StateWord)
    {X : α → Fin (x₀.count + y₀.count) → Axis → ℤ}
    (u : Clover.Tracks φ G (pairPlan 2 x₀.data y₀.data) X) :
    Tendsto (fun i => recordAt l (G i) (pairPlan 2 x₀.data y₀.data) (X i)) φ
      (𝓝 (χ (cardPair x₀ y₀))) := by
  let w := clock (((Multiples.room y₀).choose:ℝ)/3)
  have e : (cardPair x₀ y₀).data = InfiniteBox.shift (pairPlan 2 x₀.data y₀.data) w := by
    simp only [cardPair,FourStrip.panel,NNReal.coe_zero,move_zero]
    rfl
  have a := (cardPair x₀ y₀).upper
  rw [e] at a
  have q : (⟨_,InfiniteBox.shift (pairPlan 2 x₀.data y₀.data) w,a⟩ : StateWord) =
      cardPair x₀ y₀ := by simp only [← e];rfl
  rw [← q]
  exact (Periodic.tracks_agree h v u a).read y


theorem Probe.near (v : Probe (↑V) G l U X₀ c x₀.data)
    (y : Probe (↑V) G l U X₁ b y₀.data)
    (h : Model l r n F ψ R₀) (g : Setting V G L l d σ)
    (x : InRange (↑V) L X₂) (z : InRange (↑V) L Y₂) (t : InRange (↑V) L T₂)
    (p : Short (↑V) G U)
    (e : Choice.Converges (↑V) (regulator l (boxes G X₂ Y₂ T₂)) χ)
    (i₁ : Tendsto (fun i => (G i).a*(P₂ i:ℝ)) (↑V) (𝓝 H))
    (i₂ : Tendsto (fun i => (G i).a*(S₀ i:ℝ)) (↑V) (𝓝 (τ:ℝ))) :
    Tendsto (physicalAt G l (fun i => face 2 (U i) (S₀ i)
      (push 1 (P₂ i) (X₀ i)) (X₁ i)) X₂ Y₂ T₂) (↑V)
      (𝓝 (c * conj b * reflection χ (advance (travel x₀ (axis 1 H)) τ) y₀)) := by
  obtain ⟨Z,a₀,u⟩ := v
  obtain ⟨Z',a₁,u'⟩ := y
  have i₀ := track_axis a₀ 1 i₁
  have g₀ := Clover.grows_of_scale (g.scale x z t)
  have k₀ : Clover.Tracks (↑V) G (travel x₀ (axis 1 H)).data
      (fun i => translateTicks 1 (Z i) (P₂ i)) := by
    change Clover.Tracks _ _ (InfiniteBox.shift x₀.data (Space.flat (axis 1 H))) _
    rw [Space.flat_axial (by decide : (1:Axis) ≠ 2)]
    exact i₀
  have u₀ := joint_card h g₀ e (advance (travel x₀ (axis 1 H)) τ) y₀
    (X:=fun i => combine (translateTicks 1 (Z i) (P₂ i)) (Z' i) (S₀ i))
    (combine_tracks g.fine k₀ a₁ i₂)
  rw [reflection,← mul_assoc]
  refine (u₀.const_mul (c * conj b * InfiniteBox.sign y₀.data)).congr' ?_
  filter_upwards [u,u',x.thick g.wide,z.thick g.wide,t.thick g.wide,(x.long g.wide).above p,
    (z.long g.wide).above p,(t.long g.wide).above p] with i f₁ f₂ x₁ x₂ x₃ a₁ a₂ a₃
  exact (shifted_read (f₁.2.push 1 (P₂ i)) f₂.2 (f₂.1 2).2 x₁ x₂ x₃ a₁ a₂ a₃ (S₀ i)).symm

#print axioms joint_card
#print axioms Probe.near

end YMCS.Marked.InfiniteBox.Frozen
