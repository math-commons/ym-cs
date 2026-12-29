import CircuitMirror

/-!
# Two perpendicular strip tests for the same pair of clover insertions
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

lemma short_of_tracks (w : Tendsto (fun i => (G i).a*(U i:ℝ)) φ (𝓝 H₀)) :
    Short φ G U :=
  ⟨H₀+1,(w.eventually (gt_mem_nhds (lt_add_one H₀))).mono fun _ p => p.le⟩

lemma spin_back (U : α → ℕ) (X₀ : α → Input → ℂ) :
    Circuit.spin (flipAt 1 U X₀) = turned U (Circuit.spin X₀) := by
  funext i
  exact Freeze.back_turn cyc 1 (U i) (X₀ i)

theorem Probe.inputs (v : Probe (↑V) G l U X₀ c a) (y : Probe (↑V) G l U X₁ b a')
    (h : Model l r k F ψ R₀) (g : Setting V G L l d σ)
    (w : Tendsto (fun i => (G i).a*(U i:ℝ)) (↑V) (𝓝 (H/2)))
    (p : Inside a (fun _ => H)) (p' : Inside a' (fun _ => H)) :
    Inputs V G L l U X₀ (turned U X₁) ∧
      Inputs V G L l U (Circuit.spin X₀) (Circuit.spin (turned U X₁)) := by
  have s := short_of_tracks w
  have z := y.back 2 g.fine w
  have q := reverse_inside p' 2
  have q₂ := reverse_inside q 2
  have q₁ := reverse_inside q 1
  refine ⟨⟨s,z.within 2,v.source h g s ⟨p.2.1,fun j => (p.2.2 j 2).1⟩,
      (z.back 2 g.fine w).source h g s ⟨q₂.2.1,fun j => (q₂.2.2 j 2).1⟩⟩,
    ⟨s,(z.within 1).mono fun _ e => ⟨e.1.rename cyc,e.2.rename cyc⟩,
      v.rotated h g s p.2.1 (fun j => (p.2.2 j 1).1),?_⟩⟩
  rw [← spin_back]
  exact (z.back 1 g.fine w).rotated h g s q₁.2.1 (fun j => (q₁.2.2 j 1).1)

#print axioms short_of_tracks
#print axioms spin_back
#print axioms Probe.inputs

end YMCS.Marked.InfiniteBox.Frozen
