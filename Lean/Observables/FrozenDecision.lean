import FrozenDecode

/-!
# A single bounded integer sum detects convergence of all first volume readings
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

lemma Code.test (C : Code r T) (d : DiscreteLaws r φ A S) (b : Reads φ A W₀ V₀)
    (a : q ∈ candidates n r) :
    Choice.Converges φ A (mixture S q) ↔
      Tendsto (fun i => C.read (V₀ i)) φ (𝓝 (C.label q)) :=
  ⟨C.limit b,fun k => (C.recognize d b a).mpr
    ((C.close a k).mono fun _ z => Code.winner z)⟩

theorem Code.unique [φ.NeBot] (C : Code r T) (d : DiscreteLaws r φ A S)
    (b : Reads φ A W₀ V₀) :
    (∃! q, q ∈ candidates n r ∧ Choice.Converges φ A (mixture S q)) ↔
      ∃ z, Tendsto (fun i => C.read (V₀ i)) φ (𝓝 z) := by
  constructor
  · rintro ⟨q,⟨_,v⟩,_⟩
    exact ⟨_,C.limit b v⟩
  rintro ⟨z,k⟩
  obtain ⟨V,e⟩ := Ultrafilter.exists_le φ
  obtain ⟨q,a,y⟩ := d V e
  have w := tendsto_nhds_unique (k.mono_left e) (C.limit (b.refine e) y)
  rw [w] at k
  exact ⟨q,⟨a,(C.test d b a).mpr k⟩,fun _ u => C.distinct u.1 a
    (tendsto_nhds_unique (C.limit b u.2) k)⟩

theorem Code.residual (C : Code r T) (d : DiscreteLaws r φ A S) (b : Reads φ A W₀ V₀) :
    Tendsto (fun i => dist (C.read (V₀ i)) (C.label (C.guess (C.read (V₀ i))))) φ (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro V u
  obtain ⟨q,a,y⟩ := d V u
  have e := (C.limit (b.refine u) y).dist (tendsto_const_nhds (x:=C.label q))
  rw [dist_self] at e
  refine e.congr' ?_
  filter_upwards [C.stable (b.refine u) a y] with i z
  rw [z]

theorem rational (h : Model l r n F ψ R₀) :
    ∃ (Q : Fin n → Mass.Trial) (j : Fin n) (T : RealTest h.S j (Mass.word ∘ Q)),
      Nonempty (Code r T) := by
  obtain ⟨Q,j,⟨T⟩⟩ := Periodic.real_rational h
  exact ⟨Q,j,T,codes T r⟩

#print axioms Code.test
#print axioms Code.unique
#print axioms Code.residual
#print axioms rational

end YMCS.Marked.InfiniteBox.Frozen
