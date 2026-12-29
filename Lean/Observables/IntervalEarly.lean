import IntervalSites

/-!
# Supply the short-time values from actual clover moments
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

variable {n : ℕ} {X Y : Samples n} {ρ b : ℝ}
variable {P : Fin n → Label} {S : Finset (Fin n)} {x y : Marks w n}
variable {A : ℝ → ℕ+} {L : Period}

variable {o : α → Mesh 1} {u v : ℝ}


def BelowTime (k : ℤ) (A : ℝ → ℕ+) (n : ℕ) (u v b : ℝ) :=
  ∀ m : ℕ, m ≤ n → ∀ X : Samples m, X ∈ separated m →
    X.1 0 = u → X.1 1 = v → X.1 2 < b → Known k A X

lemma BelowTime.aux (a : BelowTime k A n u v b) (l : 1 ≤ n)
    (h : L ∈ sizes) (p : 0 < ρ) (x : L 0 = u) (y : L 1 = v) (d : 4*ρ < b) :
    Known k A (dimensions h p, (0:Locations 1)) :=
  a 1 l _ ⟨shorter_pos h p,fun i j g => (g (Subsingleton.elim i j)).elim⟩ x y d

lemma split_clearance (s : IsSplit X ρ) (i : Fin n) : stamp X i + 4*ρ < X.1 2 :=
  s.1 _ (contains_phase X i)

lemma early_plain (a : BelowTime k A n (X.1 0) (X.1 1) b)
    (l : 1 ≤ n) (h : X ∈ separated n) (p : 0 < ρ)
    (s : IsSplit X ρ) (d : X.1 2 < b) (z : Tendsto w H (approach thermalNode X.1))
    (e : M.size = X.1 2 - 2*ρ) (P : Fin n → Label) (S : Finset (Fin n))
    (R : Arm w H) (r : R.size < 2*ρ) :
    ∃ c, Tendsto (fun i => plain k (sideArm h.1 z 0) (sideArm h.1 z 1) M
      (commonTest k X ρ P S w) i (R.len i)) H (𝓝 c) := by
  let B := joinedArm M R
  have g : ∀ i, stamp X i < B.size := by
    intro i
    change _ < M.size + R.size
    linarith only [e,R.pos,split_clearance s i,p]
  have f : B.size < b := by
    change M.size + R.size < b
    linarith only [r,e,d]
  have j := retime_separated h B.pos g
  have c := a n le_rfl (retime X B.size) j rfl rfl f
  have m : 4*ρ < b := by
    let i : Fin n := ⟨0,l⟩
    linarith only [stamp_nn h.1 i,split_clearance s i,d]
  have q := rectangle_limit (X:=X) h.1 z B
  have o := space_rectangle h.1 z B
  have t := transplant_retimed B.pos g h.1 z q o
  obtain ⟨c₀,w₀⟩ := c.borrow j.1 p (a.aux l j.1 p rfl rfl m) t P S
  refine ⟨c₀,w₀.congr' ?_⟩
  exact (transplant_exact j.1 k h.1 p P S z q o).mono fun i y => y.symm

theorem transfer_curve [H.NeBot] (a : BelowTime k A n (X.1 0) (X.1 1) b)
    (l : 1 ≤ n) (h : X ∈ separated n) (p : 0 < ρ) (s : IsSplit X ρ)
    (d : X.1 2 < b) (z : Tendsto w H (approach thermalNode X.1))
    (e : M.size = X.1 2 - 2*ρ)
    (P : Fin n → Label) (S : Finset (Fin n))
    (c : Control k (sideArm h.1 z 2) (sideArm h.1 z 0) (sideArm h.1 z 1) M
      (commonTest k X ρ P S w)) :
    ∃ f, OrdinaryLimit k (sideArm h.1 z 2) (sideArm h.1 z 0) (sideArm h.1 z 1) M
      (commonTest k X ρ P S w) f :=
  c.continue_from_short (show 0 < 2*ρ by positivity) fun _ hs w =>
    early_plain a l h p s d z e P S (gapArm c.small hs) w

#print axioms BelowTime.aux
#print axioms split_clearance
#print axioms early_plain
#print axioms transfer_curve

end YMCS.Marked.XJ.Match.GapContinuation
