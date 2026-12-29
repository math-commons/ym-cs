import IntervalLimit

/-!
# Ordinary signed readings as functions of the empty time
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.GapContinuation
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}
variable {f g : ℝ → ℂ} {r d t : ℝ} {k : ℤ}

variable {T U V M : Arm w H} {W : α → Input → ℂ}


def physicalLog (k : ℤ) (L : Period) : ℝ :=
  if h : L ∈ sizes then (balance_limit k h zero_lt_one).choose else 0

lemma physicalLog_limit (k : ℤ) {L : Period} (h : L ∈ sizes) :
    Tendsto (fun R => balance R k 1) (approach thermalNode L) (𝓝 (physicalLog k L)) := by
  rw [physicalLog,dif_pos h]
  exact (balance_limit k h zero_lt_one).choose_spec

def ratio (k : ℤ) (t u v q : ℝ) : ℝ :=
  Real.exp (physicalLog k ![u,v,q] - q / t * physicalLog k ![u,v,t])

lemma ratio_pos (k : ℤ) (t u v q : ℝ) : 0 < ratio k t u v q := Real.exp_pos _

lemma ratio_limit (k : ℤ) (T U V S : Arm w H) (a : Tendsto (fun i => (w i).a) H (𝓝 0)) :
    Tendsto (weights T S U V k) H (𝓝 (ratio k T.size U.size V.size S.size)) := by
  have p := physicalLog_limit k (rect_pos S U V)
  have q := physicalLog_limit k (rect_pos T U V)
  have d : Tendsto (fun j => (S.len j:ℝ) / T.len j) H (𝓝 (S.size / T.size)) :=
    (S.reaches.div T.reaches T.pos.ne').congr fun j =>
      mul_div_mul_left _ _ (w j).pos.ne'
  exact ((p.comp (rect_limit S U V a)).sub (d.mul (q.comp (rect_limit T U V a)))).rexp.congr
    fun j => congrArg Real.exp (penalty_eq T S U V k j).symm

def joinedArm (M S : Arm w H) : Arm w H where
  len i := M.len i + S.len i
  big i := (M.big i).trans (Nat.le_add_right _ _)
  size := M.size + S.size
  pos := add_pos M.pos S.pos
  reaches := (M.reaches.add S.reaches).congr fun i => by push_cast; ring

def plain (k : ℤ) (U V M : Arm w H) (W : α → Input → ℂ) (i : α) (s : ℕ) :=
  expectation (beta 1 (w i).a) k (pullTest (dim (M.len i+s) (U.len i) (V.len i)) (W i))

structure Control (k : ℤ) (T U V M : Arm w H) (W : α → Input → ℂ) : Prop where
  small : Tendsto (fun i => (w i).a) H (𝓝 0)
  estimate : ∃ D : ℝ, ∀ᶠ i in H, ∃ c ≤ D,
    Estimate (beta 1 (w i).a) k (T.len i) (U.len i) (V.len i) (M.len i) (W i) c

structure OrdinaryLimit (k : ℤ) (T U V M : Arm w H)
    (W : α → Input → ℂ) (f : ℝ → ℂ) : Prop extends Control k T U V M W where
  reaches : ∀ S : Arm w H, Tendsto (fun i => plain k U V M W i (S.len i)) H (𝓝 (f S.size))

lemma OrdinaryLimit.weighted (h : OrdinaryLimit k T U V M W f) :
    SlabLimit k T U V M.len W
      (fun s => (ratio k T.size U.size V.size (M.size+s) : ℂ) * f s) := by
  refine ⟨h.small,h.estimate,fun S => ?_⟩
  exact (ratio_limit k T U V (joinedArm M S) h.small).ofReal.mul (h.reaches S)

theorem ordinary_unique [H.NeBot]
    {ι : Type} {G : Filter ι} [G.NeBot] {o : ι → Mesh 1}
    {T' U' V' M' : Arm o G} {W' : ι → Input → ℂ}
    (a : OrdinaryLimit k T U V M W f) (b : OrdinaryLimit k T' U' V' M' W' g)
    (e : T.size = T'.size) (x : U.size = U'.size) (y : V.size = V'.size)
    (z : M.size = M'.size) (p : 0 < t)
    (h : ∀ s, 0 < s → s < t → f s = g s) : ∀ s, 0 < s → f s = g s := by
  have q := b.weighted.extendible
  rw [← e,← x,← y,← z] at q
  intro s hs
  have l := interval_unique a.weighted.extendible q p
    (fun d hd v => congrArg (_ * ·) (h d hd v)) s hs
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ratio_pos _ _ _ _ _).ne') l

#print axioms physicalLog_limit
#print axioms ratio_pos
#print axioms ratio_limit
#print axioms OrdinaryLimit.weighted
#print axioms ordinary_unique

end YMCS.Marked.XJ.Match.GapContinuation
