import PacketStart

/-!
# The volume cost on balanced small boxes fits in any prescribed fraction of the separation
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


lemma level_ratios (h : 0 < F) (hc : 0 < c) (i : ∀ j, c < periods M F j ∧ periods M F j < 2*c)
    (a : F/2 ≤ x) (b : x ≤ 2*F) (l : ℕ+) (q : ℕ) :
    WindowSize (c/8) (c^3) (x*l.val^q) (meshSteps l q M) := by
  have y (j : Axis) : c/8*(x*l.val^q) ≤ ((meshSteps l q M j).val:ℝ) ∧
      ((meshSteps l q M j).val:ℝ) ≤ c*(x*l.val^q) := by
    obtain ⟨m,t⟩ := i j
    rw [periods,div_mul_eq_mul_div,lt_div_iff₀ h] at m
    rw [periods,div_mul_eq_mul_div,div_lt_iff₀ h] at t
    change _ ≤ ((↑((M j).val*l.val^q)):ℝ) ∧ ((↑((M j).val*l.val^q)):ℝ) ≤ _
    rw [Nat.cast_mul,Nat.cast_pow,← mul_assoc,← mul_assoc]
    have x₀ : 0 ≤ (l.val:ℝ)^q := by positivity
    constructor
    · exact mul_le_mul_of_nonneg_right
        (by linarith only [m,mul_le_mul_of_nonneg_left b hc.le]) x₀
    · exact mul_le_mul_of_nonneg_right
        (by linarith only [t,mul_le_mul_of_nonneg_left a hc.le]) x₀
  refine ⟨fun j => (y j).1,?_⟩
  rw [count_formula,← mul_pow,pow_succ,sq]
  exact mul_le_mul (mul_le_mul (y 0).2 (y 1).2 (by positivity) ((Nat.cast_nonneg _).trans (y 0).2))
    (y 2).2 (by positivity) (mul_self_nonneg _)

def sizeLimit (V C d : ℝ) := min 1 (min V (d/(1+|C|)))

lemma sizeLimit_pos (v : 0 < V) (g : 0 < d) : 0 < sizeLimit V C d := by
  unfold sizeLimit
  positivity

lemma volume_rate (p : 0 < c) (e : c < sizeLimit V C d) :
    c^3 ≤ V ∧ |C| * c^3 ≤ d*c ∧ d*c ≤ d := by
  obtain ⟨a,t⟩ := lt_min_iff.mp e
  obtain ⟨u,g⟩ := lt_min_iff.mp t
  have h := (lt_div_iff₀ (by positivity : 0 < 1+|C|)).mp g
  have y : |C| * c ≤ d := by linarith
  have s : c*c ≤ c := mul_le_of_le_one_right p.le a.le
  have q : c^3 ≤ c*c := by rw [pow_succ,sq]; exact mul_le_of_le_one_right (by positivity) a.le
  refine ⟨q.trans (s.trans u.le),?_,mul_le_of_le_one_right ((by positivity : 0 ≤ |C| * c).trans y) a.le⟩
  exact (mul_le_mul_of_nonneg_left q (abs_nonneg _)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right y p.le)

#print axioms level_ratios
#print axioms sizeLimit_pos
#print axioms volume_rate

end YMCS.Marked.XJ.Match.Compatible
