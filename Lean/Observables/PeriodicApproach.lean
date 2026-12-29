import PeriodicBind

/-!
# Approximating every continuum period schedule by the same cutoff laws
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

def realBox (l : ℕ) (D₀ : α → Period) (i : α) (x : StateWord) :=
  physical l x.data (D₀ i)

lemma fixed_read (l : ℕ) (x : StateWord) (c : Clear x.data D)
    (t : Tendsto G φ (approach thermalNode D)) :
    Tendsto (fun i => regulator l G i x) φ (𝓝 (physical l x.data D)) := by
  let B := Corner.Clover.listBatch (fun _ : Fin 1 => x) (fun _ => 1)
  have y : Tendsto (thermalNode ∘ G) φ (𝓝 (0,D)) := tendsto_comap_iff.mp t
  exact (B.follows y.fst_nhds).single l t 0 c

lemma late_fixed (e : Escape φ D₀) (x : StateWord) :
    ∀ᶠ i in φ, Clear x.data (D₀ i) :=
  eventually_clear e x.data.labels x.upper.1 tendsto_const_nhds

lemma fixed_many (l : ℕ) (e : Escape φ D₀) (G : β → Mesh 1)
    (t : ∀ i, Tendsto G (η i) (approach thermalNode (D₀ i))) (x : StateWord) :
    ∀ᶠ i in φ, Tendsto (fun w => regulator l G w x) (η i) (𝓝 (realBox l D₀ i x)) :=
  (late_fixed e x).mono fun i c => fixed_read l x c (t i)

lemma grows_bind (e : Escape φ D₀) (G : β → Mesh 1)
    (t : ∀ i, Tendsto G (η i) (approach thermalNode (D₀ i))) :
    Growing (φ.bind η) G := by
  have b (i) : Tendsto (thermalNode ∘ G) (η i) (𝓝 (0,D₀ i)) := tendsto_comap_iff.mp (t i)
  refine ⟨bind_limit (g:=fun _ => (0:ℝ)) (.of_forall fun i => (b i).fst_nhds)
    tendsto_const_nhds,fun k => ?_⟩
  exact bind_growth (fun i => tendsto_pi_nhds.mp (b i).snd_nhds k) (e k)

theorem continuum (h : Model l r n F ψ R₀) (e : Escape φ D₀) :
    Admits φ (realBox l D₀) h.S := by
  let η (i : α) : Filter (Mesh 1) := approach thermalNode (D₀ i)
  have t (i : α) : Tendsto id (η i) (approach thermalNode (D₀ i)) := tendsto_id
  refine (lattice h (grows_bind e id t)).descend ?_ (fixed_many l e id t)
  filter_upwards [late_fixed e empty] with i c
  exact ((Torus.Continuum.thermal_limit one_pos (l:ℤ) one_pos).1.2 _ c.1).1

#print axioms fixed_read
#print axioms late_fixed
#print axioms fixed_many
#print axioms grows_bind
#print axioms continuum

end YMCS.Marked.InfiniteBox.Periodic
