import FirstReady

/-!
# A fixed-torus criterion involving only links and projected plaquettes
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.First
open Torus Torus.Cells TreeQuotient Finset Matrix
open YM.Exterior YM.Precision
open scoped Classical
variable {c f n l : ℕ+} {M : Shape}
open Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData
open AnalyticHistory AnalyticHistory.Powers
open YM.Next.Free (crossW motion motion_walk motion_zero knock_entry)
variable {β τ μ D : ℝ} {F : Torus.Field (fine l M) → ℝ}
    {h : Fits M n} {A : Matrix (Body 1 (n*l)) (Body 1 n) ℝ}
    {R : Matrix (Body 2 (n*l)) (Body 2 n) ℝ}
open YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Ward.Path Torus.Vacuum.Slice.Continuation.Combined.Axial YMCS.SpatialCost
variable {k : ℤ} {p : Setup l τ k} {B : Branch l M β τ F}
    {L : AngleSlot M → AngleSlot (fine l M) → ℝ}
    {u i j : Axis} {x : Site (fine l M)} {a b : Color}
open YMCS.Marked.XJ.Match.Compatible
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
variable {N : Shape} {q H G : ℝ}


def smallRate (μ : ℝ) (r _t : ℝ) := r ≤ min μ 1

lemma choose_rate (hm : 0 < μ) : NearZero (smallRate μ) :=
  ⟨min μ 1,lt_min hm one_pos,fun _ _ e => ⟨1,one_pos,fun _ _ _ => e⟩⟩

lemma ready (p : Setup l τ k) (hd : 0 < D)
    (s : smallRate μ p.s₂.r p.t) (h : (3*Real.exp 3 * D)^2 < (l.val:ℝ))
    (a : DifferenceTest l τ μ D) : Rates p μ D := by
  obtain ⟨w,u⟩ := le_min_iff.mp s
  refine ⟨w,?_,a⟩
  have e : moveFactor p ≤ Real.exp 3 := Real.exp_le_exp.mpr (by linarith)
  refine le_trans (b:=3*Real.exp 3*D) (by gcongr) ?_
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr h.le

theorem two_construction (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l m : ℕ+, Odd l.val → Odd m.val → 32 ≤ l.val → 32 ≤ m.val →
      L < l.val → L < m.val → Nat.Coprime l.val m.val → ∀ k : ℤ,
      ∀ P Q : ℝ → ℝ → Prop, NearZero P → NearZero Q →
      ∃ (p : Setup l τ k.natAbs) (q : Setup m τ k.natAbs),
      P p.s₂.r p.t ∧ Q q.s₂.r q.t ∧
      (Required p → Required q →
      ∀ {g R : ℝ}, 0 < g → 0 < R → FixedTorusLimit g k R) := by
  obtain ⟨μ,D,r,u,b⟩ := first_difference ht
  obtain ⟨L,t⟩ := direct_construction ht
  refine ⟨max L ((3*Real.exp 3*D)^2),?_⟩
  intro l m x y a c e f s k P Q v w
  obtain ⟨e,g⟩ := max_lt_iff.mp e
  obtain ⟨f,h⟩ := max_lt_iff.mp f
  obtain ⟨p,q,⟨p₀,p₁⟩,⟨q₀,q₁⟩,z⟩ := t l m x y a c e f s k _ _
    (NearZero.both v (choose_rate r)) (NearZero.both w (choose_rate r))
  exact ⟨p,q,p₀,q₀,fun i j => z
    (apply_steps (ready p u p₁ g (b l x (by omega))) i)
    (apply_steps (ready q u q₁ h (b m y (by omega))) j)⟩

#print axioms choose_rate
#print axioms ready
#print axioms two_construction

end YMCS.Descent.First
