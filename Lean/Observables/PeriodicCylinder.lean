import PeriodicRays

/-!
# Classification with either finite or infinite time at each spatial base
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

open Torus.ObservationGrid (cell)
variable {B : α → Cylinder.Base} {τ : α → Option ℝ}

lemma Ends.fixed (b : Ends φ B τ) (l : ℕ) (x : StateWord) :
    ∀ᶠ i in φ, Tendsto (fun w => realBox l (periodsAt B) w x)
      (ray τ i) (𝓝 (Choice.observations l B τ i x)) := by
  filter_upwards [Cylinder.along_bases x.data.labels x.upper.1 b.1 b.2.1
    tendsto_const_nhds] with i c
  exact ray_tends l B τ (fun _ => x.data) i c

theorem Ends.classify (b : Ends φ B τ) (h : Model l r n F ψ R₀) :
    Admits φ (Choice.observations l B τ) h.S :=
  (continuum h b.escape).descend (.of_forall (live τ)) (b.fixed l)

theorem Ends.moving (b : Ends φ B τ) (h : Model l r n F ψ R₀)
    (v : Tendsto Y φ (𝓝 ξ)) (w : Upper (InfiniteBox.shift ⟨p,ξ⟩ u)) :
    Agrees φ (Choice.observations l B τ)
      (fun i => Choice.atTime l (B i) ⟨p,Y i⟩ (τ i)) ⟨_,_,w⟩ := by
  refine (real_moving h b.escape (v.comp (ray_first φ τ)) w).descend ?_ (b.fixed l _)
  filter_upwards [Cylinder.along_bases p (injective_shift w) b.1 b.2.1 v] with i c
  exact ⟨live τ i,ray_tends l B τ (fun j => ⟨p,Y j⟩) i c⟩

theorem cylinder (h : Model l r n F ψ R₀)
    (a : Tendsto (fun i => (B i).x) φ atTop) (b : Tendsto (fun i => (B i).y) φ atTop) :
    Admits φ (fun i x => Cylinder.limit l (B i).x (B i).y x.data) h.S :=
  Ends.classify (τ:=fun _ => none) (B:=B)
    ⟨a,b,fun _ => Eventually.of_forall fun _ => trivial⟩ h

#print axioms Ends.fixed
#print axioms Ends.classify
#print axioms Ends.moving
#print axioms cylinder

end YMCS.Marked.InfiniteBox.Periodic
