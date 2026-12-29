import DepthPull

set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum Torus.ObservationGrid
open Torus.Vacuum.Slice.Continuation.Combined.Axial
open RegularCover

/-- The two qualitative addition tests refer only to live inputs
at a fixed, bounded physical coupling band on each individual grid. -/
theorem addition_reduction {τ : ℝ} (ht : 0 < τ) (k : ℤ) :
    ∃ (l m : ℕ+) (r : Recipe l τ k) (s : Recipe m τ k)
      (P Q : ℝ → Shape) (R V W b d E E' : ℝ) (H H' : ℕ),
      Odd l.val ∧ Odd m.val ∧ 32 ≤ l.val ∧ 32 ≤ m.val ∧ Nat.Coprime l.val m.val ∧
      Measurement r P R V b ∧ Measurement s Q R W d ∧
      Tracing r.setup r.γ r.D E H ∧ Tracing s.setup s.γ s.D E' H' ∧
      (AddTest r.setup → AddTest s.setup → PartitionLimit k) := by
  obtain ⟨l,m,r,s,P,Q,R,V,W,b,d,E,E',H,H',o,j,hl,hm,c,i,n,tr,ts,h⟩ := one_step_reduction ht k
  exact ⟨l,m,r,s,P,Q,R,V,W,b,d,E,E',H,H',o,j,hl,hm,c,i,n,tr,ts,
    fun a b => h (tr.of_add ht a) (ts.of_add ht b)⟩

end YMCS.Descent
