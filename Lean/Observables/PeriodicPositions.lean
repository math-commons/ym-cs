import PeriodicApproach

/-!
# The same finite readings determine every converging separated configuration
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

lemma grid_limit {m : ℕ} (P : Plan m) (D : Period) :
    Tendsto (fun o : Observation 1 m => o.grid)
      (approach fieldNode (location P D)) (approach thermalNode D) := by
  have t : Tendsto fieldNode (approach fieldNode (location P D) : Filter (Observation 1 m))
      (𝓝 (0,location P D)) := tendsto_comap
  exact tendsto_comap_iff.mpr (t.fst_nhds.prodMk_nhds t.snd_nhds.fst_nhds)

lemma injective_shift (w : Upper (InfiniteBox.shift ⟨p,ξ⟩ u)) : Function.Injective ξ :=
  fun _ _ a => w.1 (congrArg (· + u) a)

theorem real_moving (h : Model l r n F ψ R₀) (e : Escape φ D₀)
    (v : Tendsto Y φ (𝓝 ξ)) (w : Upper (InfiniteBox.shift ⟨p,ξ⟩ u)) :
    Agrees φ (realBox l D₀) (fun i => physical l ⟨p,Y i⟩ (D₀ i)) ⟨_,_,w⟩ := by
  let L (i : α) := location ⟨p,Y i⟩ (D₀ i)
  let η (i : α) : Filter (Observation 1 m) := approach fieldNode (L i)
  have b (i) : Tendsto (fun o => o.grid) (η i) (approach thermalNode (D₀ i)) :=
    grid_limit _ _
  have t : Tendsto sites (φ.bind η) (𝓝 ξ) := by
    refine bind_limit ?_ v
    filter_upwards [eventually_all.mpr fun k => (e k).eventually (eventually_gt_atTop 0)] with i a
    have z : Tendsto fieldNode (η i) (𝓝 ((0:ℝ),L i)) := tendsto_comap
    have d : Tendsto sites (η i) (𝓝 (unwrap (L i))) :=
      ((unwrap_continuous m).tendsto _).comp z.snd_nhds
    rw [show L i = location ⟨p,Y i⟩ (D₀ i) from rfl,unwrap_location _ a] at d
    exact d
  refine (joint (O:=id) h (grows_bind e _ b) t w).descend ?_ (fixed_many l e _ b _)
  filter_upwards [eventually_clear e p (injective_shift w) v] with i a
  exact (Torus.Continuum.correlation_limit one_pos (l:ℤ) one_pos p).2 (L i) a

#print axioms grid_limit
#print axioms injective_shift
#print axioms real_moving

end YMCS.Marked.InfiniteBox.Periodic
