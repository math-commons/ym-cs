import CircuitMatch

/-!
# Local boundedness in both strip orientations from ordinary moving readings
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
open Corner.Circuit (Short spin Source turned Inputs)

lemma Probe.diagonal (v : Probe (↑V) G l U X₀ c a) (h : Model l r n F ψ R₀)
    (g : Setting V G L l d σ) (p : Short (↑V) G U)
    (b : Function.Injective a.pos) (o : Axis) (u : ∀ j, 0 < a.pos j o)
    (x : InRange (↑V) L X₂) (z : InRange (↑V) L Y₂) (t : InRange (↑V) L T₂) :
    ∃ y, Tendsto (physicalAt G l (fun i => face o (U i) 0 (X₀ i) (X₀ i)) X₂ Y₂ T₂)
      (↑V) (𝓝 y) := by
  have u₀ := Clover.grows_of_scale (g.scale x z t)
  obtain ⟨_,_,e⟩ := Periodic.lattice h u₀ V le_rfl
  obtain ⟨_,a₀⟩ := Choice.upward (pair_separate b b u u)
  have y := Periodic.tracks_agree h u₀ (Z₀:=fun i =>
    Fin.append (translateTicks o (v.choose i) 0) (reverseTick o ∘ v.choose i))
    (track_duo g.fine v.choose_spec.1 o) a₀
  exact ⟨_,((y.read e).const_mul (c * conj c * signAt o a)).congr'
    (v.evaluation v g x z t p o (fun _ => 0)).symm⟩

lemma Probe.source (v : Probe (↑V) G l U X₀ c a) (h : Model l r n F ψ R₀)
    (g : Setting V G L l d σ) (p : Short (↑V) G U) (b : Upper a) :
    Source V G L l U X₀ :=
  ⟨v.within 2,fun _ _ _ => v.diagonal h g p b.1 2 b.2⟩

open Cyclic

lemma Probe.rotated (v : Probe (↑V) G l U X₀ c a) (h : Model l r n F ψ R₀)
    (g : Setting V G L l d σ) (p : Short (↑V) G U)
    (b : Function.Injective a.pos) (u : ∀ j, 0 < a.pos j 1) :
    Source V G L l U (Circuit.spin X₀) := by
  refine ⟨(v.within 1).mono fun _ e => ⟨e.1.rename cyc,e.2.rename cyc⟩,?_⟩
  intro X Y T x y t
  obtain ⟨z,e⟩ := v.diagonal h g p b 1 u y t x
  refine ⟨z,e.congr' ?_⟩
  filter_upwards [v.within 1] with i a₀
  unfold physicalAt
  rw [atBox_turn (Freeze.face_cont a₀.1.cont a₀.1.cont _ _ _)]
  unfold Circuit.spin Freeze.face
  simp only [show ∀ f g : Input → ℂ, rename cyc (f*g) = rename cyc f * rename cyc g
    from fun _ _ => rfl,Freeze.push_turn,Freeze.back_turn]
  rfl

#print axioms Probe.diagonal
#print axioms Probe.source
#print axioms Probe.rotated

end YMCS.Marked.InfiniteBox.Frozen
