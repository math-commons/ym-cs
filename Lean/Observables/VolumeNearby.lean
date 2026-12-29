import VolumePositions

/-!
# One reflected bound on an entire neighborhood of each separated configuration
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
open BoxControl (priceAt price_limit small cheap)
variable {Z₀ : Period → ℝ} {z : ℝ}
variable {A B D : Beam} {u v M : ℝ}
open Five.Exterior.LimitRank (pref Fast)


variable {E : ℝ} {α : Type} {φ : Filter α} {D₃ : α → Period}
open Variation (factor deviation)

open Corner.Clover (recordAt Growing Batch)
variable {G₁ : α → Mesh 1} {Z₁ : α → Fin m → Axis → ℤ}

open Torus.ObservationGrid (cell)
variable {V₁ W₁ : ℝ}

variable {X Y Z : ℝ}

variable {ξ : Locations m} {U : Set (Locations m)} {Y₀ : α → Locations m}

lemma nearby_caps (s : Scalar l r) (h : Valid ⟨p,ξ⟩) :
    ∃ H R : ℝ, 0 ≤ H ∧ ∀ᶠ y in 𝓝 ξ, Capped l ⟨p,y⟩ H R := by
  have g : Growing ((𝓝 ξ) ×ˢ deepBoxes) Prod.snd :=
    ⟨deep_growing.1.comp tendsto_snd,fun i => (deep_growing.2 i).comp tendsto_snd⟩
  obtain ⟨H,a,q⟩ := running_caps s h g tendsto_fst
  obtain ⟨W,w,J,d,j⟩ := mem_prod_iff.mp q
  obtain ⟨U,u,V,v,b⟩ := mem_prod_iff.mp (eventually_comap.mp
    (show ∀ᶠ m in deepBoxes, m ∈ J from d))
  obtain ⟨R,y⟩ := eventually_atTop.1 (show ∀ᶠ t in atTop, t ∈ V from v)
  refine ⟨H,R+1,a,?_⟩
  filter_upwards [w] with η i
  intro A B D a c e
  have w := tendsto_comap_iff.mp (rect_limit D A B BoxControl.shrinks)
  have f := tendsto_pi_nhds.mp w.snd_nhds
  have t := (f 0).min ((f 1).min (f 2))
  have g : R < min ((rect_size D A B) 0) (min ((rect_size D A B) 1) ((rect_size D A B) 2)) :=
    lt_min ((lt_add_one R).trans_le a)
      (lt_min ((lt_add_one R).trans_le c) ((lt_add_one R).trans_le e))
  filter_upwards [w.fst_nhds u,t.eventually (lt_mem_nhds g)] with z p₁ p₂
  exact j (Set.mk_mem_prod i (b (Set.mk_mem_prod p₁ (y _ p₂.le)) (rectangle D A B z) rfl))

def PricedFrom (Z₀ : Period → ℝ) (z : ℝ) (d n : ℕ) (μ M : ℝ) :=
  ∀ j ≥ n, Ticket Z₀ z d j μ ∧ M ≤ length j

lemma price_from (f : Replicas.Profile l Z₀) (g : Fast (Stress.rect Z₀) z d (pref d) μ) (M : ℝ) :
    ∀ᶠ n in atTop, PricedFrom Z₀ z d n μ M := by
  obtain ⟨N,t⟩ := eventually_atTop.1 ((tickets f g).and
    (Cylinder.length_top.eventually (eventually_ge_atTop M)))
  exact (eventually_ge_atTop N).mono fun _ y _ i => t _ (y.trans i)

lemma PricedFrom.compare (k : PricedFrom Z₀ z d n μ M) (f : Replicas.Profile l Z₀)
    (j : 0 < d) (h : Valid P) (o : Room P n)
    (cap : Capped l P H M) (p : 0 ≤ H) (i : ∀ e, length n < L e) :
    dist (physical l P L) (view l P n n n) ≤
      volumeConstant H d * relativeVolume L (length n) * exp (-(μ/3))^n := by
  rw [← edge_cost_eq d n μ p (zero_le_one.trans
    (relative_ge (BoxControl.positive o.1) (fun e => (i e).le)))]
  exact (k n le_rfl).1.rectangle j f o h cap p (k n le_rfl).2 i le_rfl

#print axioms nearby_caps
#print axioms price_from
#print axioms PricedFrom.compare

end YMCS.Marked.InfiniteBox
