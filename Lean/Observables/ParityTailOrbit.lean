import ParityTailFlat
import ParityTailCovariance
/-!
# The Schur symbol and coupling on the actual terminal frame
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.Carry
open Torus Torus.Cells Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open Torus.Vacuum.Slice.Continuation.Combined.Axial
open Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open YMCS.AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.HighForm.Series
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
variable {M N : Shape}
open Torus.WilsonLoop.Marked.Ball.Slot.PairSum (parent_gap)
local notation "siteGap" => Torus.WilsonLoop.Marked.Ball.Slot.PairSum.gap
namespace Transport
variable {F G : Frame r X z} {n : ℕ}
open Real
variable {q : Setup l τ 0} {C : ℝ}

def Preserves (K : SchurEdge F G) := ∀ A : F.Cov,
  Schur.Orbit τ F.grid F.scale A → Schur.Orbit τ G.grid G.scale (K.next A)

lemma across {F' G' : Frame r X z} {K : SchurEdge F G} {K' : SchurEdge F' G'}
    (d : F = F') (e : G = G') (w : HEq K K') (a : Preserves K) : Preserves K' := by
  subst F' G'
  cases eq_of_heq w
  exact a

lemma at_edge (v : Passage r X z ρ) (ht : 0 < τ) (T : v.Core) :
    Preserves (v.edgeOf ht (v.form T)) := by
  intro A b
  exact Schur.Orbit.advance (l:=l) (M:=v.w.M) b r.block

lemma rep_norm (e : F = G) (A : G.Tangent) :
    ‖representative (Frame.pullTangent e A)‖ = ‖representative A‖ := by subst G; rfl

lemma coordinates (A : Fields M) (i : AngleSlot M) : |links A i| ≤ ‖A‖ := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (A i.2 i.1.1) i.1.2).trans
    ((norm_le_pi_norm (A i.2) i.1.1).trans (norm_le_pi_norm A i.2))

lemma plain {T : Fields M → Fields N} (a : Reaches l τ n T) (k : Priced q C)
    (x : Fields M) (f : Face N) :
    |diff (links (T x)) f| ≤ C / ((l.val:ℝ)^n)^2 * ‖x‖ := by
  obtain ⟨o,d,_⟩ := a.decay k
  have w : Fades x 0 0 ‖x‖ := by
    intro i
    simpa only [neg_zero,zero_mul,Real.exp_zero,mul_one] using coordinates x i
  have b := d _ _ _ _ le_rfl q.s₂.disk.data.pos.le (norm_nonneg _) w f
  rw [neg_zero,zero_mul,Real.exp_zero,mul_one,← pow_mul,Nat.mul_comm 2 n,pow_mul] at b
  exact b

end Transport
namespace Linked
variable (t : Linked r X ρ initial h) (ht : 0 < τ) (T : t.Cores)

theorem orbit (i : ℕ) (hi : i ≤ h.n+1) :
    Schur.Orbit τ (t.frame i).grid (t.frame i).scale ((t.schur ht T).cov i) := by
  induction i with
  | zero =>
    rw [SchurPath.cov]
    exact .start _ ((t.schur ht T).step 0).positive
  | succ i ih =>
    let j : Fin (h.n+1) := ⟨i,hi⟩
    have a := Transport.across (t.before j) (t.after j) (t.schur_at ht T j).symm
      (Transport.at_edge (t.edge j) ht (T j))
    rw [show (t.schur ht T).cov (i+1) = _ from (t.schur ht T).advance_cov j]
    exact a _ (ih (by omega))

theorem last_ratio :
    (t.frame 0).scale = (l.val:ℝ)^(h.n+1) * (t.frame (h.n+1)).scale := by
  rw [t.scale 0 (by omega),Nat.sub_zero,t.output]
  rfl

#print axioms Transport.plain
#print axioms orbit
#print axioms last_ratio
end Linked
end YMCS.Marked.XJ.Match.Compatible.Carry
end
