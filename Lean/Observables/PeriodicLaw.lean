import CornerMixture

/-!
# One finite family of sector laws controls all periodic cutoff schedules
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical ComplexOrder NNReal InnerProductSpace
namespace YMCS.Marked.InfiniteBox.Periodic
open Torus Torus.Bridge Torus.Rigid
open Discrete
open Corner.Clover (Growing Tracks recordAt)
open Choice (Converges mixture Probability Tests sumAt character)
open Selected (Model)
open Multiples (Sectors)
variable {α β : Type*} {φ : Filter α} {η : α → Filter β} {G : α → Mesh 1}
variable {r s n m l : ℕ} {a : Plan m} {D : Period} {u : Period}
variable {O : α → Observation 1 m} {Y : α → Locations m} {D₀ : α → Period}
variable {p : Fin m → Label} {ξ : Locations m}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {F : CommonTime.Flow E} {ψ : StateWord → E} {R₀ : E →L[ℂ] E →L[ℂ] E}
variable {h : Model l r n F ψ R₀} {S : Sectors F ψ R₀ n} {q : Fin n → ℝ}
variable {A : α → StateWord → ℂ} {C : β → StateWord → ℂ} {f : α → ℂ} {g : β → ℂ}
variable {V : Ultrafilter α} {W : Ultrafilter β}
variable {χ : StateWord → ℂ} {x : StateWord} {R : Fin m → StateWord}

def Admits (φ : Filter α) (A : α → StateWord → ℂ) (S : Sectors F ψ R₀ n) :=
  ∀ V : Ultrafilter α, ↑V ≤ φ → ∃ q, Probability q ∧ Choice.Converges (↑V) A (mixture S q)

def Agrees (φ : Filter α) (A : α → StateWord → ℂ) (f : α → ℂ) (x : StateWord) :=
  Tendsto (fun i => f i - A i x) φ (𝓝 0)

def regulator (l : ℕ) (G : α → Mesh 1) (i : α) := Corner.Clover.sample l (G i)

lemma lattice (h : Model l r n F ψ R₀) (b : Growing φ G) :
    Admits φ (regulator l G) h.S :=
  fun _ y => b.sectors h.scalar h.theory h.rep h.S y

lemma Agrees.refine {δ : Filter α} (b : Agrees φ A f x) (e : δ ≤ φ) : Agrees δ A f x :=
  b.mono_left e

lemma Agrees.read (b : Agrees φ A f x) (c : Choice.Converges φ A χ) :
    Tendsto f φ (𝓝 (χ x)) := by
  have y := Tendsto.add b (c x)
  simpa only [sub_add_cancel,zero_add] using y

lemma winding_tracks (p : Fin m → Label) (v : Tendsto (fun i => sites (O i)) φ (𝓝 ξ)) :
    Corner.Clover.Tracks φ (fun i => (O i).grid) ⟨p,ξ⟩ (fun i => Discrete.winding (O i)) := by
  intro j d
  simp only [winding_eq]
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp v j) d

lemma winding_record (o : Observation 1 m) (l : ℕ) (a : Plan m) :
    recordAt l o.grid a (Discrete.winding o) = Torus.reading 1 l a.labels o := by
  simp only [recordAt,winding_mod,Torus.reading]

theorem joint (h : Model l r n F ψ R₀) (b : Growing φ (fun i => (O i).grid))
    (v : Tendsto (fun i => sites (O i)) φ (𝓝 ξ))
    (w : Upper (InfiniteBox.shift ⟨p,ξ⟩ u)) :
    Agrees φ (regulator l (fun i => (O i).grid)) (fun i => Torus.reading 1 l p (O i))
      ⟨_,_,w⟩ := by
  unfold Agrees
  rw [tendsto_iff_ultrafilter]
  intro V y
  obtain ⟨q,_,t⟩ := lattice h b V y
  have d := ((winding_tracks p v).refine y).transport h.scalar h.theory h.rep (b.refine y) w t
  simpa only [winding_record,sub_self] using d.sub (t ⟨_,_,w⟩)

#print axioms lattice
#print axioms Agrees.refine
#print axioms Agrees.read
#print axioms winding_tracks
#print axioms winding_record
#print axioms joint

end YMCS.Marked.InfiniteBox.Periodic
