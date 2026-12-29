import DepthAny
import UniformTower

/-! Select two coprime odd blocks with the same physical box tests.
Both the paper tests and the sparse tests are equivalent to PartitionLimit.
The tests themselves remain hypotheses. -/
set_option autoImplicit false
open Real Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements Bridge.Chart ShortTrace
open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
open YMCS.Depth
variable {l m : ℕ+} {k : ℤ} {τ R t x y V b σ : ℝ}

/-- Everything guaranteed at the selected band grid, including the price
for absolute errors and the link to the bare observable. -/
structure Measurement (r : Recipe l τ k) (P : ℝ → Shape) (R V b : ℝ) : Prop where
  radius : 0 < R
  volume : 0 < V
  rate : 0 < b
  inside : 54*R^3 ≤ r.V
  room : 54*R^3 ≤ V*fraction R
  universal : Universal r P R V b
  samples : Samples r P R b
  cert : Certified r P R V b
  priced : Priced r.setup r.γ r.D R V b
  reads : Reads r P R
  criterion : PartitionLimit k ↔ r.gridTest R P

theorem selectable (h : TestedCoupled l τ k) (hl : 32 ≤ l.val) (ht : 0 < τ)
    (s₀ : CanonicalPrices k) :
    ∃ (r : Recipe l τ k) (V b : ℝ), 0 < V ∧ 0 < b ∧
      ∀ R, 0 < R → 54*R^3 ≤ r.V → 54*R^3 ≤ V*fraction R →
        ∃ P, Measurement r P R V b := by
  obtain ⟨q,γ,A,C,μ,w,ready⟩ := setup_both h
  obtain ⟨p,m,f,b,r⟩ := choose_inner w ready
  obtain ⟨_,_,_,_,_,s⟩ := r.ready_along hl ht b
  obtain ⟨b₀,V,hb,x,y⟩ := priced_grid hl ht b s f
  obtain ⟨U,d,c⟩ := control hl ht b s f
  obtain ⟨H,z⟩ := c.charges
  let t : Recipe l τ k := ⟨p,γ,A,_,U,d,H,physical hl ht b s,z⟩
  refine ⟨t,V,b₀,x,hb,?_⟩
  intro R v i j
  obtain ⟨P,z₀,z₁⟩ := universal_choice (r := t) (y _ v).1
  obtain ⟨σ,g,u⟩ := center_window (by omega) ht b v
  exact ⟨P,v,x,hb,i,j,z₀,z₀.samples (y _ v).2 hb v j g u,z₁,(y _ v).2,fun _ _ _ a => z₁.tracks hb v j a s₀ g u,
    z₁.iff (by omega) hb v i j s₀ g u⟩

end
end YMCS.Torus.ObservationGrid

namespace YMCS.Descent
open Torus Torus.Vacuum Torus.ObservationGrid
open Torus.Vacuum.Slice.Continuation.Combined.Axial
open RegularCover

theorem depth_criterion {τ : ℝ} (ht : 0 < τ) (k : ℤ) :
    ∃ (l m : ℕ+) (r : Recipe l τ k) (s : Recipe m τ k)
      (P Q : ℝ → Shape) (R V W b d : ℝ),
      Odd l.val ∧ Odd m.val ∧ 32 ≤ l.val ∧ 32 ≤ m.val ∧ Nat.Coprime l.val m.val ∧
      Measurement r P R V b ∧ Measurement s Q R W d ∧
      (PartitionLimit k ↔ Sparse r P s Q R) ∧ (PartitionLimit k ↔ Paper r P s Q R) := by
  obtain ⟨L,h⟩ := uniform_smooth_input ht
  obtain ⟨l,m,_,_,v,u,o,j,c⟩ := Refinements.odd_blocks (max L 32)
  have hl : 32 ≤ l.val := by exact_mod_cast (le_max_right L 32).trans v.le
  have hm : 32 ≤ m.val := by exact_mod_cast (le_max_right L 32).trans u.le
  obtain ⟨⟨_,x⟩,sm⟩ := h l o hl ((le_max_left _ _).trans_lt v)
  obtain ⟨⟨_,y⟩,sn⟩ := h m j hm ((le_max_left _ _).trans_lt u)
  have z := canonical_profiles k
  obtain ⟨r,V,b,hv,_,f⟩ := selectable (coupled_iteration (by omega) ht x sm k) hl ht z
  obtain ⟨s,W,d,hw,_,g⟩ := selectable (coupled_iteration (by omega) ht y sn k) hm ht z
  obtain ⟨R,p,q,a⟩ := common_radius (lt_min hv hw) (lt_min r.charges.1 s.charges.1)
  have w := (fraction_pos p).le
  obtain ⟨P,i⟩ := f R p (q.trans (min_le_left _ _))
    (a.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) w))
  obtain ⟨Q,n⟩ := g R p (q.trans (min_le_right _ _))
    (a.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) w))
  exact ⟨l,m,r,s,P,Q,R,V,W,b,d,o,j,hl,hm,c,i,n,
    depth_equivalence z p (by omega) (by omega) c i.reads n.reads i.criterion.mpr⟩

end YMCS.Descent
