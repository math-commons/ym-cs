import CircuitSlideNear

/-!
# Disjoint local offsets sample the same spatial plateau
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

lemma Probe.start (v : Probe (↑V) G l U X₀ c x₀.data)
    (y : Probe (↑V) G l U X₁ b y₀.data)
    (h : Model l r n F ψ R₀) (g : Setting V G L l d σ)
    (x : InRange (↑V) L X₂) (z : InRange (↑V) L Y₂) (t : InRange (↑V) L T₂)
    (p : Short (↑V) G U)
    (e : Choice.Converges (↑V) (regulator l (boxes G X₂ Y₂ T₂)) χ) :
    Tendsto (physicalAt G l (fun i => face 2 (U i) 0 (X₀ i) (X₁ i)) X₂ Y₂ T₂)
      (↑V) (𝓝 (c * conj b * reflection χ x₀ y₀)) := by
  have a := v.near y h g x z t p e (P₂:=fun _ => 0) (S₀:=fun _ => 0)
    (H:=0) (τ:=0) (by simp) (by simp)
  have i : axis 1 0 = 0 := by ext; simp [axis]
  simpa only [i,Space.travel_zero,advance_zero,Freeze.push_zero] using a

theorem Probe.spatial (v : Probe (↑V) G l U X₀ c x₀.data)
    (y : Probe (↑V) G l U X₁ b y₀.data)
    (h : Model l r n F ψ R₀) (g : Setting V G L l d σ)
    (x : InRange (↑V) L X₂) (z : InRange (↑V) L Y₂) (t : InRange (↑V) L T₂)
    (w : Tendsto (fun i => (G i).a*(U i:ℝ)) (↑V) (𝓝 H)) (s : 0 ≤ H)
    (a : Probability q) (e : Choice.Converges (↑V) (regulator l (boxes G X₂ Y₂ T₂)) (mixture h.S q))
    (j : ℕ) (u : 0 < j) :
    Circuit.Spatial (↑V) G (Circuit.distant G l X₂ Y₂ T₂
      (stepAt (fun i => U i+1) j) X₀ (turned U X₁)) (c * conj b * h.limit q x₀ y₀) := by
  cases j with
  | zero => omega
  | succ j =>
    let τ : ℝ≥0 := ⟨j * H,by positivity⟩
    have w₁ : Tendsto (fun i => (G i).a*((U i+1:ℕ):ℝ)) (↑V) (𝓝 H) := by
      simpa only [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_zero] using w.add g.fine
    have w₂ : Tendsto (fun i => (G i).a*((j*(U i+1):ℕ):ℝ)) (↑V) (𝓝 (τ:ℝ)) := by
      change Tendsto _ _ (𝓝 ((j:ℝ)*H))
      push_cast
      simpa only [Nat.cast_add,Nat.cast_one,mul_left_comm (j:ℝ)] using w₁.const_mul (j:ℝ)
    refine ⟨_,(steady_space h a x₀ y₀ τ).const_mul (c * conj b),fun m _ M p => ?_⟩
    refine (v.near y h g x z t (short_of_tracks w) e p w₂).congr fun i => ?_
    simp only [physicalAt,Freeze.face,Circuit.distant,stepAt,turned,
      show U i + j*(U i+1)+1 = (j+1)*(U i+1) by ring]

#print axioms Probe.start
#print axioms Probe.spatial

end YMCS.Marked.InfiniteBox.Frozen
