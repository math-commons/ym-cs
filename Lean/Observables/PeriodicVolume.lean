import PeriodicInteger

/-!
# The same sectors for a full fixed-mesh volume limit followed by cutoff removal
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

def expandAt (i : α) := (atTop : Filter ℕ).map (fun t => (i,t))

def tiled (G : α → Mesh 1) (i : α × ℕ) := retile (G i.1) i.2

def firstVolume (l : ℕ) (G : α → Mesh 1) (i : α) (x : StateWord) :=
  frozenValue l (G i) x.data (InfiniteBox.round x.data (G i))

lemma expand_live (i : α) : (expandAt i).NeBot := by unfold expandAt;infer_instance

lemma expand_fst (φ : Filter α) : Tendsto Prod.fst (φ.bind expandAt) φ := by
  refine tendsto_def.mpr fun V a => ?_
  change ∀ᶠ w in φ.bind expandAt, w.1 ∈ V
  rw [eventually_bind]
  filter_upwards [a] with i w
  exact eventually_map.mpr (.of_forall fun _ => w)

lemma tile_grows (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) :
    Growing (φ.bind expandAt) (tiled G) := by
  refine ⟨v.comp (expand_fst φ), fun d => tendsto_atTop.mpr fun R => ?_⟩
  refine eventually_bind.mpr (.of_forall fun i => eventually_map.mpr ?_)
  have t : Tendsto (fun n : ℕ => (G i).a*n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (G i).pos
  filter_upwards [eventually_ge_atTop 2,t.eventually (eventually_ge_atTop R)] with n b w
  change R ≤ (G i).a * (((retile (G i) n).sides d).val:ℝ)
  rwa [show ((retile (G i) n).sides d).val = n from max_eq_right b]

lemma stable_late (s : ThermalBound.Scalar l r) (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) :
    ∀ᶠ i in φ, ∃ d μ, d ≤ r ∧ Thermodynamic (beta 1 (G i).a) l d μ := by
  obtain ⟨δ,p,w⟩ := Five.Exterior.Counts.lattice_stable s
  exact (v.eventually (gt_mem_nhds p)).mono fun i d => w (G i) d

lemma tile_words (s : ThermalBound.Scalar l r) (v : Tendsto (fun i => (G i).a) φ (𝓝 0))
    (x : StateWord) :
    ∀ᶠ i in φ, Tendsto (fun w => regulator l (tiled G) w x)
      (expandAt i) (𝓝 (firstVolume l G i x)) := by
  filter_upwards [stable_late s v] with i b
  obtain ⟨_,_,_,g⟩ := b
  rw [expandAt,tendsto_map'_iff]
  exact frozen_value g x.data (InfiniteBox.round x.data (G i))

theorem volume_first (h : Model l r n F ψ R₀) (v : Tendsto (fun i => (G i).a) φ (𝓝 0)) :
    Admits φ (firstVolume l G) h.S :=
  (lattice h (tile_grows v)).descend (.of_forall expand_live) (tile_words h.scalar v)

#print axioms expand_live
#print axioms expand_fst
#print axioms tile_grows
#print axioms stable_late
#print axioms tile_words
#print axioms volume_first

end YMCS.Marked.InfiniteBox.Periodic
