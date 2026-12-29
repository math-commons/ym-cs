import DepthMeasured

set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum Torus.ObservationGrid
open Torus.Vacuum.Slice.Continuation.Combined.Axial
open RegularCover

/-- Two actual selections exist without a signed hypothesis. The final
implication isolates a sufficient statement about their centered rows. -/
theorem signed_reduction {τ : ℝ} (ht : 0 < τ) (k : ℤ) :
    ∃ (l m : ℕ+) (r : Recipe l τ k) (s : Recipe m τ k)
      (P Q : ℝ → Shape) (R V W b d E E' : ℝ) (H H' : ℕ),
      Odd l.val ∧ Odd m.val ∧ 32 ≤ l.val ∧ 32 ≤ m.val ∧ Nat.Coprime l.val m.val ∧
      Measurement r P R V b ∧ Measurement s Q R W d ∧
      Tracing r.setup r.γ r.D E H ∧ Tracing s.setup s.γ s.D E' H' ∧
      (SignedTest r.setup r.γ r.D E H → SignedTest s.setup s.γ s.D E' H' → PartitionLimit k) := by
  obtain ⟨L₁,h⟩ := uniform_trial_input ht
  obtain ⟨L₂,g⟩ := classical_jets ht
  let L := max L₁ L₂
  obtain ⟨l,m,_,_,v,u,o,j,c⟩ := Refinements.odd_blocks (max L 32)
  have hl : 32 ≤ l.val := by exact_mod_cast (le_max_right L 32).trans v.le
  have hm : 32 ≤ m.val := by exact_mod_cast (le_max_right L 32).trans u.le
  have le := max_lt_iff.mp ((le_max_left L 32).trans_lt v)
  have me := max_lt_iff.mp ((le_max_left L 32).trans_lt u)
  obtain ⟨⟨_,x⟩,sm⟩ := h l o hl le.1
  obtain ⟨⟨_,y⟩,sn⟩ := h m j hm me.1
  have a₁ := (g l o (by omega) le.2).2
  have a₂ := (g m j (by omega) me.2).2
  have z := canonical_profiles k
  obtain ⟨r,V,b,E,H,hv,_,tr,f⟩ := traced_selection
    (trial_coupled_iteration (by omega) ht x sm (fun n => (a₁ n).1) k) hl ht z a₁
  obtain ⟨s,W,d,E',H',hw,_,ts,g⟩ := traced_selection
    (trial_coupled_iteration (by omega) ht y sn (fun n => (a₂ n).1) k) hm ht z a₂
  obtain ⟨R,p,q,a⟩ := common_radius (lt_min hv hw) (lt_min r.charges.1 s.charges.1)
  have w := (fraction_pos p).le
  obtain ⟨P,i⟩ := f R p (q.trans (min_le_left _ _))
    (a.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) w))
  obtain ⟨Q,n⟩ := g R p (q.trans (min_le_right _ _))
    (a.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) w))
  refine ⟨l,m,r,s,P,Q,R,V,W,b,d,E,E',H,H',o,j,hl,hm,c,i,n,tr,ts,?_⟩
  intro h₁ h₂
  apply pattern_sufficient (by omega) (by omega) c i n
  intro t x y a
  exact ⟨traced_first tr i h₁ a m,traced_second ts n h₂ a (by omega)⟩

end YMCS.Descent
