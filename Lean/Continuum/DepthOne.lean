import DepthReduction
import DepthTailBound

set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum Torus.ObservationGrid
open Torus.Vacuum.Slice.Continuation.Combined.Axial
open RegularCover

def FixedSteps {l : ℕ+} {τ : ℝ} {k : ℤ} (p : Setup l τ k) (h : ℕ) :=
  ∃ (B η : ℝ), 0 ≤ B ∧ 0 ≤ η ∧ YMCS.AnalyticHistory.exposure (price p) h * η ≤ 1/8 ∧
    comparedStep p η B

/-- Two actual selections exist without a signed hypothesis. The final
implication uses only the single-step estimate on each chosen setup. -/
theorem one_step_reduction {τ : ℝ} (ht : 0 < τ) (k : ℤ) :
    ∃ (l m : ℕ+) (r : Recipe l τ k) (s : Recipe m τ k)
      (P Q : ℝ → Shape) (R V W b d E E' : ℝ) (H H' : ℕ),
      Odd l.val ∧ Odd m.val ∧ 32 ≤ l.val ∧ 32 ≤ m.val ∧ Nat.Coprime l.val m.val ∧
      Measurement r P R V b ∧ Measurement s Q R W d ∧
      Tracing r.setup r.γ r.D E H ∧ Tracing s.setup s.γ s.D E' H' ∧
      (FixedSteps r.setup H → FixedSteps s.setup H' → PartitionLimit k) := by
  obtain ⟨l,m,r,s,P,Q,R,V,W,b,d,E,E',H,H',o,j,hl,hm,c,i,n,tr,ts,h⟩ := signed_reduction ht k
  refine ⟨l,m,r,s,P,Q,R,V,W,b,d,E,E',H,H',o,j,hl,hm,c,i,n,tr,ts,?_⟩
  rintro ⟨A,z,v,w,p,f⟩ ⟨B,y,u,k',q,g⟩
  exact h (tr.signed f v w p) (ts.signed g u k' q)

end YMCS.Descent
