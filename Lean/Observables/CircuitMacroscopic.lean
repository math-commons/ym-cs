import CircuitDisjoint

/-!
# Plateau for two reflected words at a macroscopic time separation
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

theorem Probe.plateau (v : Probe (↑V) G l U X₀ c x₀.data)
    (y : Probe (↑V) G l U X₁ b y₀.data)
    (h : Model l r n F ψ R₀) (g : Setting V G L l d σ)
    (x : InRange (↑V) L X₂) (z : InRange (↑V) L Y₂) (t : InRange (↑V) L J)
    (u : ∀ᶠ i in (V:Filter α), 4*L i ≤ Y₂ i)
    (i₀ : 2*(Circuit.spanSize d+1) < p₀) (j : 0 < n₀) (j₀ : 2*n₀ < p₀)
    (w : Tendsto (fun i => (G i).a*(U i:ℝ)) (↑V) (𝓝 (H/2)))
    (q₀ : Inside x₀.data (fun _ => H)) (q₁ : Inside y₀.data (fun _ => H))
    (a : Probability q)
    (e : Choice.Converges (↑V) (regulator l (boxes G X₂ Y₂ (stepAt J p₀))) (mixture h.S q)) :
    Tendsto (physicalAt G l (fun i => face 2 (U i) (n₀*J i-(U i+1))
      (X₀ i) (X₁ i)) X₂ Y₂ (stepAt J p₀)) (↑V)
      (𝓝 (c * conj b * h.limit q x₀ y₀)) := by
  obtain ⟨d₀,d₁⟩ := v.inputs y h g w q₀ q₁
  have a₀ : 0 ≤ H/2 := (half_pos (q₀.1 2)).le
  have i₁ := d₀.recover d₁ g x z t u i₀ j j₀ (fun i => U i+1)
    (v.spatial y h g x z (t.multiply (by omega : 0 < p₀)) w a₀ a e)
  refine i₁.congr' ?_
  filter_upwards [((t.multiply j).long g.wide).above (short_of_tracks w)] with i k
  unfold stepAt at k
  simp only [Circuit.readPair,physicalAt,stepAt,turned,Freeze.face,
    show U i + (n₀*J i-(U i+1)) + 1 = n₀*J i by omega]

#print axioms Probe.plateau

end YMCS.Marked.InfiniteBox.Frozen
