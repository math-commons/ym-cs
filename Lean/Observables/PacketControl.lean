import PacketSupply

/-!
# A summable bound for the actual adjacent readings
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {α : Type} {H : Filter α} {w : α → Mesh 1}

open GapContinuation
variable {n : ℕ} {X : Samples n} {P : Fin n → Label} {k : ℤ}
variable {l m : ℕ+} {h b F G τ V : ℝ} {D : ℝ → ℂ} {L : Period}
variable {M : Shape} {A : Locations n}

open Cross Cross.Gram Cross.Gram.Board Cross.Gram.Board.Mobile
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover renaming observed → outputLaw, fraction → windowFraction
open YMCS.Torus.Vacuum.Comparison
variable {a : ℝ} {N : Shape}

open Real
variable {I J : Laws M} {x y c R B E D₀ : ℝ}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.ObservationGrid YMCS.Depth
variable {p : Setup l τ k} {γ ξ d C W : ℝ} {j : ℕ}

open YMCS.Torus.Cells
variable {s : ℝ} {I₀ J₀ : Laws (Cells.fine l M)} {S : CapScheme l τ k}

open YMCS.MarkedIntegral (Bounded)
variable {f : Field (Cells.fine l M) → ℂ} {g : Field M → ℂ}
variable {Q : Comparison.Cut l M} {r β ρ σ η δ : ℝ}

variable {W₀ : Laws N} {A₀ : ℝ} {i : ℕ}

variable {φ : Fin n → Field (Cells.fine l M) → ℂ}
  {ψ : Fin n → Field M → ℂ} {w : Fin n → ℝ} {Y₀ : Field M}
  {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Z₀ : Ω → ℂ} {L₀ : Fin n → Ω → ℂ}

variable {G₀ κ θ D₁ : ℝ} {q : ℕ}

open YMCS.Torus.Vacuum.Slice (rateOut)
variable {Y : Field M → ℝ} {path : Ladder p γ ξ A₀ C ρ W₀ i F Y I J}
variable {t : StartMark n}

variable {S₀ : LadderScheme l τ k} {H₁ : Shape}

variable {u : ℝ × ℕ}

def fineLaw (l : ℕ+) (τ : ℝ) (k : ℤ) (M : Shape) (u : ℝ × ℕ) (j : ℕ) :=
  outputLaw l τ k (u.2-(j+1)) (l.val*(u.1*l.val^j)) (Cells.fine l (meshSteps l j M))

def Passes (D : Allowance S₀) (κ G₀ : ℝ) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (u : ℝ × ℕ) (j : ℕ) :=
  let N := meshSteps l D.step M
  let F := u.1*l.val^D.step
  ∃ (H : Shape) (W : Laws H) (Y : Field N → ℝ) (I J : Laws N)
    (path : Ladder S₀.setup S₀.rate S₀.bound D.offset S₀.slope S₀.rate₀ W (u.2-D.step) F Y I J),
    Transported κ G₀ D.rate ((1/2)^j) path
      (fineLaw l τ k M u j) (u.1*l.val^j) A P

def passCost (n : ℕ) (D : Allowance S₀) (κ G₀ : ℝ) :=
  1+finalCost n l G₀ κ D.constant D.rate D.lo D.hi

def PacketControl (S : LadderScheme l τ k) (M : Shape) (A : Locations n)
    (P : Fin n → Label) (F : ℝ) :=
  ∃ (D : Allowance S) (κ G₀ : ℝ) (J : ℕ), 1 ≤ κ ∧ 1 ≤ G₀ ∧
    ∀ᶠ u in band F, Offered D M u ∧ ∀ j, J ≤ j → j < u.2 → Passes D κ G₀ M A P u j


variable {D₂ : Allowance S₀}

lemma pass_shift (e : 1 < l.val) (c : 1 ≤ κ) (b : 1 ≤ G₀)
    (v : Offered D₂ M u) (q : 0 < u.1) (p : Passes D₂ κ G₀ M A P u j) :
    ShiftEstimate (fineLaw l τ k M u j) (u.1*l.val^j) τ A P (passCost n D₂ κ G₀) ((1/2)^j) := by
  obtain ⟨_,_,_,_,_,path,h⟩ := p
  exact h.close (norm_pos_iff.mp (observed_mass _ _ _ _ _ (by positivity))) (by positivity)
    e S₀.expense b c D₂.pos D₂.save D₂.good v.1 v.2.1

lemma PacketControl.step (e : 1 < l.val) (f : 0 < F)
    (z : (periods M F,A) ∈ separated n) (p : PacketControl S₀ M A P F) :
    StepControl l τ k M A P F := by
  obtain ⟨D,κ,G₀,J,c,b,w⟩ := p
  let B := passCost n D κ G₀
  have g : 0 ≤ B := add_nonneg zero_le_one
    (finalCost_pos (zero_le_one.trans b) (zero_le_one.trans c) _ _ _ _ _ _)
  obtain ⟨K,t⟩ := eventually_atTop.mp (grids_apart e f z)
  have m : Tendsto Prod.fst (band F) (𝓝 F) := tendsto_fst
  have a := summable_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  refine ⟨fun j => (n:ℝ)*(2^n*B^n)*(1/2)^j,max J K,a.mul_left _,?_⟩
  filter_upwards [w,m.eventually (lt_mem_nhds f)] with u h r j y l₀
  rw [change_formula _ _ _ _ _ _ _ _ l₀]
  have x := pass_shift e c b h.1 r (h.2 j (by omega) l₀)
  exact shift_price (norm_pos_iff.mp (observed_mass _ _ _ _ _ (by positivity)))
    (t _ (by omega)) g (by positivity) x

#print axioms pass_shift
#print axioms PacketControl.step

end YMCS.Marked.XJ.Match.Compatible
