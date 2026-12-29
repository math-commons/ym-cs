import PeriodicLaw

/-!
# Descend cluster laws and moving readings through iterated limits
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

lemma lift_live [φ.NeBot] (a : ∀ᶠ i in φ, (η i).NeBot) : (φ.bind η).NeBot := by
  rw [neBot_iff,ne_eq,← eventually_false_iff_eq_bot,eventually_bind]
  intro w
  obtain ⟨_,u,b⟩ := (a.and w).exists
  exact u.ne (eventually_false_iff_eq_bot.mp b)

lemma lift_limit {z : ℂ} (a : ∀ᶠ i in ↑V, Tendsto g (η i) (𝓝 (f i)))
    (u : (W:Filter β) ≤ (V:Filter α).bind η) (b : Tendsto g (↑W) (𝓝 z)) :
    Tendsto f (↑V) (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  by_contra c
  have y := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp c)
  have w : ∀ᶠ j in ↑W, ε/2 ≤ dist (g j) z := by
    apply Eventually.filter_mono u
    rw [eventually_bind]
    filter_upwards [a,y] with i d k
    filter_upwards [Metric.tendsto_nhds.mp d _ (half_pos p)] with j t
    linarith [dist_triangle (f i) (g j) z,dist_comm (f i) (g j)]
  obtain ⟨_,d,k⟩ := (w.and (Metric.tendsto_nhds.mp b _ (half_pos p))).exists
  exact k.not_ge d

theorem Admits.descend (a : Admits (φ.bind η) C S) (w : ∀ᶠ i in φ, (η i).NeBot)
    (b : ∀ x, ∀ᶠ i in φ, Tendsto (fun j => C j x) (η i) (𝓝 (A i x))) : Admits φ A S := by
  intro V v
  haveI := lift_live (w.filter_mono v)
  obtain ⟨W,u⟩ := Ultrafilter.exists_le ((V:Filter α).bind η)
  obtain ⟨q,p,c⟩ := a W (u.trans (bind_mono v (.of_forall fun _ => le_rfl)))
  exact ⟨q,p,fun x => lift_limit ((b x).filter_mono v) u (c x)⟩

lemma Agrees.descend (a : Agrees (φ.bind η) C g x)
    (w : ∀ᶠ i in φ, (η i).NeBot ∧ Tendsto g (η i) (𝓝 (f i)))
    (b : ∀ᶠ i in φ, Tendsto (fun j => C j x) (η i) (𝓝 (A i x))) :
    Agrees φ A f x :=
  from_bind (ψ:=η) ((w.and b).mono fun _ c => ⟨c.1.1,c.1.2.sub c.2⟩) a

#print axioms lift_live
#print axioms lift_limit
#print axioms Admits.descend
#print axioms Agrees.descend

end YMCS.Marked.InfiniteBox.Periodic
