import StepRows

/-!
# Successive linearized readings as tests on the old grids
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical NNReal YMCS.AbsoluteSeries
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path YMCS.Ward.Curvature
open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {M N P : Shape} {i j d n : ℕ} {C D K q : ℝ}
variable {X : Atlas l N} {V : Views l N}
variable {x : Site M} {y : Site N} {f g : Field M → ℂ} {S : Field M → Field N}

variable {B : Moves l N} {G : Field N → ℂ} {m : ℕ} {vac : Prop}


abbrev Reports (l : ℕ+) (N : Shape) := ∀ i, Field (subGrid l N i) → ℂ
abbrev RootsAt (l : ℕ+) (N : Shape) := ∀ i, Site (subGrid l N i)

def increment (p : Setup l τ k) (B : Moves l N) (g : Reports l N) (i : ℕ) :=
  fun U => g (i+1) (view p (B i) U) - g i U

structure RowSequence (p : Setup l τ k) (B : Moves l N) (m : ℕ) (vac : Prop)
    (C : ℝ) (n : ℕ) (x : Site (subGrid l N n)) (y : RootsAt l N) (g : Reports l N) : Prop where
  last : y n = x
  roots : ∀ i < n, y i = priorSite l N i (y (i+1))
  localAt : ∀ i ≤ n, LocalRead p (y i) (C*((l.val:ℝ)^i)^m) (g i)
  zero : ∀ i ≤ n, g i 1 = 0
  flat : vac → ∀ i ≤ n, ZeroIfFlat (g i)
  slopes : ∀ i < n, TestSlope p (increment p B g i)

variable {u : Site (subGrid l N n)} {z : RootsAt l N} {R : Reports l N}

lemma RowSequence.parents (w : RowSequence p B m vac C n u z R) (h : i ≤ n) :
    parent (dilation l n) N u = parent (dilation l i) N (z i) := by
  induction h using Nat.decreasingInduction with
  | self => rw [w.last]
  | of_succ i h ih => rw [w.roots i h,prior_parent,← ih]

def stepBound (p : Setup l τ k) (C : ℝ) (m : ℕ) :=
  fee p (C*((l.val:ℝ)^m+1))

lemma stepBound_nonneg (p : Setup l τ k) (e : 0 ≤ C) (m : ℕ) :
    0 ≤ stepBound p C m := fee_nonnegative p (by positivity)

theorem RowSequence.charge (w : RowSequence p B m vac C n u z R)
    (v : Steps p V B q d) (h : n ≤ d) (X : Atlas l N) (s : i < n) :
    inputFee p (atlasStage l N X i) (rowCost p n N u)
      (stepBound p C m * ((atlasStage l N X i).b)^m) (increment p B R i) := by
  have t := (v.step i (s.trans_le h)).pull v.bound prior_distance (w.localAt _ s)
  rw [← w.roots i s] at t
  have a := LocalRead.fee_at X (w.parents s.le) (t.sub (w.localAt _ s.le))
  rw [atlas_scale]
  have b : stepBound p C m * ((l.val:ℝ)^i)^m =
      fee p (C*((l.val:ℝ)^(i+1))^m+C*((l.val:ℝ)^i)^m) := by
    unfold stepBound fee
    rw [pow_succ (l.val:ℝ) i,mul_pow]
    ring
  rw [b]
  exact a

lemma RowSequence.vanish (w : RowSequence p B m vac C n u z R)
    (v : Steps p V B q d) (h : n ≤ d) (s : i < n) :
    increment p B R i 1 = 0 ∧ (vac → NoVacuum p (increment p B R i)) := by
  have t := v.step i (s.trans_le h)
  constructor
  · rw [increment,view,t.unit,Continuation.exp_zero,w.zero _ s,w.zero _ s.le,sub_self]
  intro b U j e
  rw [increment,w.flat b _ s _ (LocalLift.flat (t.vacuum U j e)),
    w.flat b _ s.le _ (LocalLift.flat e),sub_self]

#print axioms RowSequence.parents
#print axioms stepBound_nonneg
#print axioms RowSequence.charge
#print axioms RowSequence.vanish

end YMCS.Marked.XJ.Match.Compatible.LocalLift
