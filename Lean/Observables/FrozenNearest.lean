import FrozenCode

/-!
# A robust nearest candidate decoder for the scalar test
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

open Quantize (Fits Pairs Table rate)
open CrossTrace (Grid)
variable {M : Fin n → Grid m} {k₀ : ℕ}

open Space (travel vacuumPart)
open Selected (point point_prob)
open Choice (valueIn)

variable {Z₃ : Fin n → Fin m → ℂ}

open Quantize (tensorRows pull keep)
open FourStrip (contract)
variable {ι κ : Type} [Fintype ι] {V₁ : κ → ι → ℂ} {Z₄ : Fin n → ι → ℂ}
variable {V₂ : Fin s → Fin m → ℂ} {t₀ : Fin s}

open Periodic (RealTest Readings Partial Reads few Agrees)
variable {W₀ : Fin n → StateWord} {j₀ : Fin n} {V₀ : α → Partial j₀}
variable {T : RealTest S j₀ W₀}

variable {C₀ : Code r T} {z₀ : ℝ} {u₀ : α → ℝ}

def Code.wins (C : Code r T) (z : ℝ) (q : Fin n → ℝ) :=
  q ∈ candidates n r ∧ ∀ p ∈ candidates n r, q ≠ p → dist z (C.label q) < dist z (C.label p)

def Code.guess (C : Code r T) (z : ℝ) :=
  if h : ∃ q, C.wins z q then h.choose else 0

lemma Code.winner (a : C₀.wins z₀ q) : C₀.guess z₀ = q := by
  have h : ∃ p, C₀.wins z₀ p := ⟨q,a⟩
  rw [guess,dif_pos h]
  by_contra d
  exact (h.choose_spec.2 _ a.1 d).not_ge (a.2 _ h.choose_spec.1 (Ne.symm d)).le

lemma Code.close (C : Code r T) (a : q ∈ candidates n r)
    (b : Tendsto u₀ φ (𝓝 (C.label q))) :
    ∀ᶠ i in φ, C.wins (u₀ i) q := by
  have e : ∀ᶠ i in φ, ∀ p ∈ candidates n r,
      q ≠ p → dist (u₀ i) (C.label q) < dist (u₀ i) (C.label p) := by
    apply (finite_candidates n r).eventually_all.mpr
    intro p u
    by_cases d : q = p
    · exact .of_forall fun _ k => (k d).elim
    have t : C.label q ≠ C.label p := fun j => d (C.distinct a u j)
    have f := b.dist (tendsto_const_nhds (x:=C.label q))
    rw [dist_self] at f
    exact (f.eventually_lt (b.dist tendsto_const_nhds) (dist_pos.mpr t)).mono
      fun _ j _ => j
  exact e.mono fun _ j => ⟨a,j⟩

theorem Code.tolerance (C : Code r T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ candidates n r, ∀ z, dist z (C.label q) < δ →
      C.wins z q ∧ C.guess z = q := by
  have b : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ q ∈ candidates n r, ∀ z, dist z (C.label q) < δ →
      C.wins z q ∧ C.guess z = q := by
    apply (finite_candidates n r).eventually_all.mpr
    intro q e
    obtain ⟨ε,o,t⟩ := Metric.eventually_nhds_iff.mp (C.close e (tendsto_id (α:=ℝ)))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds o)] with δ w
    intro z d
    have a : C.wins z q := t (d.trans w)
    exact ⟨a,Code.winner a⟩
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact (h.and b).exists

#print axioms Code.winner
#print axioms Code.close
#print axioms Code.tolerance

end YMCS.Marked.InfiniteBox.Frozen
