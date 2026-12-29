import CircuitWords

/-!
# One unpriced panel of four signed clover insertions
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

def frontAt (β : ℝ) (l J r : ℕ) (L₀ : Fin m → Input → ℂ) (t : ℕ) : Grid m :=
  fun i j => atBox β l (face 2 r 0 (L₀ i) (L₀ j)) J J (t*J)

def moreAt (β : ℝ) (l J r : ℕ) (L₀ : Fin m → Input → ℂ) (s t : ℕ) : Table m :=
  fun i j => atBox β l (face 2 (r+1+r) (t*J-((r+1+r)+1))
    (crossed r L₀ i) (crossed r L₀ j)) J J ((s+t)*J)

def Supplied (φ : Filter α) (G : α → Mesh 1) (l : ℕ) (U : α → ℕ)
    (L₁ : α → Fin m → Input → ℂ) (R : Fin m → StateWord) :=
  ∃ H : ℝ, Tendsto (fun i => (G i).a*(U i:ℝ)) φ (𝓝 (H/2)) ∧
    ∀ j, Inside (R j).data (fun _ => H) ∧ Probe φ G l U (fun i => L₁ i j) 1 (R j).data

lemma Supplied.front (v : Supplied (↑V) G l U L₁ R) (h : Model l r n F ψ R₀)
    (g : Setting V G L l d σ) (t : InRange (↑V) L J) (x : 0 < p₀)
    (e : Choice.Converges (↑V) (regulator l (boxes G J J (stepAt J p₀))) (mixture h.S q))
    (i j : Fin m) :
    Tendsto (fun u => frontAt (coupling G u) l (J u) (U u) (L₁ u) p₀ i j) (↑V)
      (𝓝 (marginal q (reflectAt h.S R) i j)) := by
  obtain ⟨_,w,a⟩ := v
  have y := (a i).2.start (a j).2 h g t t (t.multiply x) (short_of_tracks w) e
  rw [map_one,one_mul,one_mul,← reflect_sum] at y
  exact y

theorem Supplied.more (v : Supplied (↑V) G l U L₁ R) (h : Model l r n F ψ R₀)
    (g : Setting V G L l d σ) (t : InRange (↑V) L J)
    (u : ∀ᶠ i in (V:Filter α), 4*L i ≤ J i)
    (x : 2*(Circuit.spanSize d+1) < p₀+n₀) (z : 0 < n₀) (z' : n₀ < p₀)
    (a : Probability q)
    (e : Choice.Converges (↑V) (regulator l (boxes G J J (stepAt J (p₀+n₀)))) (mixture h.S q))
    (i j : Pairs m) :
    Tendsto (fun u => moreAt (coupling G u) l (J u) (U u) (L₁ u) p₀ n₀ i j) (↑V)
      (𝓝 (joint q (reflectAt h.S R) i j)) := by
  obtain ⟨_,w,b⟩ := v
  have f (o : Pairs m) := (b o.1).2.cross (b o.2).2 g.fine (b o.2).1 w
  have c := (f i).plateau (f j) h g t t t u x z (by omega) (doubled_width g.fine w)
    (together_inside (b i.1).1 (b i.2).1) (together_inside (b j.1).1 (b j.2).1) a e
  rw [reflect_joint h q R (fun j => (b j).1)]
  exact c

#print axioms Supplied.front
#print axioms Supplied.more

end YMCS.Marked.InfiniteBox.Frozen
