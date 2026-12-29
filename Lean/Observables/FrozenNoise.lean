import FrozenDecision

/-!
# Recover moving correlations from just one noisy scalar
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

theorem Code.radius (C : Code r T) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (A : α → StateWord → ℂ) (φ : Filter α) (V : α → Partial j₀),
      DiscreteLaws r φ A S → Reads φ A W₀ V →
        ∀ᶠ i in φ, C.guess (C.read (V i)) ∈ candidates n r ∧
          ∀ z, dist z (C.read (V i)) < δ → C.guess z = C.guess (C.read (V i)) := by
  obtain ⟨ε,a,w⟩ := C.tolerance
  refine ⟨ε/2,half_pos a,fun A φ V h b => ?_⟩
  filter_upwards [C.late h b,(C.residual h b).eventually (gt_mem_nhds (half_pos a))]
    with i p u
  refine ⟨p.1,fun z t => (w _ p.1 z ?_).2⟩
  exact (dist_triangle z (C.read (V i)) _).trans_lt
    ((add_lt_add t u).trans_eq (add_halves ε))

def Robust (C : Code r T) (δ : ℝ) :=
  ∀ q ∈ candidates n r, ∀ z, dist z (C.label q) < 2*δ → C.guess z = q

lemma Code.robust (C : Code r T) : ∃ δ : ℝ, 0 < δ ∧ Robust C δ := by
  obtain ⟨ε,a,w⟩ := C.tolerance
  refine ⟨ε/2,half_pos a,fun p v z t => (w p v z ?_).2⟩
  rwa [two_mul,add_halves] at t

variable {δ : ℝ}

theorem Robust.agree (z : Robust C₀ δ) (p : 0 < δ)
    (d : DiscreteLaws r φ A S) (b : Reads φ A W₀ V₀)
    (u : ∀ᶠ i in φ, dist (u₀ i) (C₀.read (V₀ i)) < δ) :
    ∀ᶠ i in φ, C₀.guess (u₀ i) = C₀.guess (C₀.read (V₀ i)) := by
  filter_upwards [C₀.late d b,(C₀.residual d b).eventually (gt_mem_nhds p),u] with i e k a
  refine z _ e.1 _ ((dist_triangle _ (C₀.read (V₀ i)) _).trans_lt ?_)
  rw [two_mul]
  exact add_lt_add a k

theorem Robust.predicts (z : Robust C₀ δ) (p : 0 < δ)
    (d : DiscreteLaws r φ A S) (b : Reads φ A W₀ V₀)
    (u : ∀ᶠ i in φ, dist (u₀ i) (C₀.read (V₀ i)) < δ) (e : Agrees φ A f x) :
    Tendsto (fun i => f i - mixture S (C₀.guess (u₀ i)) x) φ (𝓝 0) := by
  refine (C₀.predicts d b e).congr' ?_
  filter_upwards [z.agree p d b u] with i a
  rw [a]

#print axioms Code.radius
#print axioms Code.robust
#print axioms Robust.agree
#print axioms Robust.predicts

end YMCS.Marked.InfiniteBox.Frozen
