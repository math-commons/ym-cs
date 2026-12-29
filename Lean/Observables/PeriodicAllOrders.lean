import PeriodicVolume

/-!
# The fixed-mesh plane reading at moving separated points uses the same tests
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

variable {i : Fin m} {c : Fin m → ℂ}

variable {U : α → Partial i} {K : Estimator S i R}

open Matrix
variable {W₀ : Fin n → StateWord} {j : Fin n} {M : Matrix (Fin n) (Fin n) ℂ}

variable {T : RealTest S j W₀} {V₀ : α → Partial j}

open Five.Exterior.Counts (Thermodynamic)
open Five.Exterior.Slab.AlongTime.Pressure (retile)
open Torus.Bridge.Chart (dim)
variable {w : Mesh 1} {P : Pattern m} {μ : ℝ} {a₀ b₀ t₀ : α → ℕ}

variable {Z : Fin m → Axis → ℤ} {Z₀ : α → Fin m → Axis → ℤ}

lemma tracks_agree (h : Model l r n F ψ R₀) (v : Growing φ G)
    (b : Corner.Clover.Tracks φ G a Z₀) (u₀ : Upper (InfiniteBox.shift a u)) :
    Agrees φ (regulator l G) (fun i => recordAt l (G i) a (Z₀ i)) ⟨_,_,u₀⟩ := by
  unfold Agrees
  rw [tendsto_iff_ultrafilter]
  intro V y
  obtain ⟨q,_,t⟩ := lattice h v V y
  have d := (b.refine y).transport h.scalar h.theory h.rep (v.refine y) u₀ t
  simpa only [sub_self] using d.sub (t ⟨_,_,u₀⟩)

theorem first_tracking (h : Model l r n F ψ R₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (b : Corner.Clover.Tracks φ G a Z₀) (u₀ : Upper (InfiniteBox.shift a u)) :
    Agrees φ (firstVolume l G) (fun i => frozenValue l (G i) a (Z₀ i)) ⟨_,_,u₀⟩ := by
  have y : Corner.Clover.Tracks (φ.bind expandAt) (tiled G) a (Z₀ ∘ Prod.fst) :=
    fun j d => (b j d).comp (expand_fst φ)
  refine (tracks_agree h (tile_grows v) y u₀).descend ?_ (tile_words h.scalar v _)
  filter_upwards [stable_late h.scalar v] with i b
  obtain ⟨_,_,_,g⟩ := b
  refine ⟨expand_live i,?_⟩
  rw [expandAt,tendsto_map'_iff]
  exact frozen_value g a (Z₀ i)

lemma frozen_translate (l : ℕ) (w : Mesh 1) (a : Plan m) (Z : Fin m → Axis → ℤ)
    (b : Axis → ℤ) : frozenValue l w a (fun j d => Z j d + b d) = frozenValue l w a Z := by
  simp only [frozenValue,record_translate]

theorem first_moving (h : Model l r n F ψ R₀)
    (v : Tendsto (fun i => (O i).grid.a) φ (𝓝 0))
    (b : Tendsto (fun i => sites (O i)) φ (𝓝 ξ))
    (u₀ : Upper (InfiniteBox.shift ⟨p,ξ⟩ u)) :
    Agrees φ (firstVolume l (fun i => (O i).grid)) (fun i => planeMesh l p ξ (O i))
      ⟨_,_,u₀⟩ := by
  have c := first_tracking h v (winding_tracks p b) u₀
  let a : Plan m := ⟨p,ξ⟩
  have y : ∀ j k, 0 < ξ j k + offset a k := (moved (P:=a) (injective_shift u₀)).2
  refine Tendsto.congr' ?_ c
  filter_upwards [stable_late h.scalar v,moved_nonnegative v b y] with i z t
  obtain ⟨_,_,_,g⟩ := z
  refine congrArg (· - _) ?_
  have e : frozenValue l (O i).grid a (movedIndex (O i) (offset a)) =
      planeMesh l p ξ (O i) := (pattern_limit g a t).limUnder_eq
  exact (frozen_translate _ _ a (Discrete.winding (O i))
    (fun k => ⌊offset a k/(O i).grid.a⌋)).symm.trans e

#print axioms tracks_agree
#print axioms first_tracking
#print axioms frozen_translate
#print axioms first_moving

end YMCS.Marked.InfiniteBox.Periodic
