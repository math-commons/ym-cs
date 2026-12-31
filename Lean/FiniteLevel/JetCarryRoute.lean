import JetCarryTick
/-!
# Appending exact edges to a history of unrestricted normalized samples
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited
variable {P : Controls} {z μ ν : ℝ} {n : ℕ} {s t u : Sample}
variable {r : Rule p} {X : Locations 2} {ρ : ℝ} {initial : Frame r X z → Prop}
  {d e : Frame r X z} {J : Law}

/-- `y j` is the input inverse coupling, with `y n` the last output.
A zero-length record is allowed for the bare case of ladder induction. -/
structure Route {r : Rule p} {X : Locations 2} {z : ℝ} (ρ : ℝ)
    (initial : Frame r X z → Prop) (P : Controls) (n : ℕ) (s t : Sample) (F μ : ℝ)
    (lastFrame : Frame r X z) (lastLaw : Law) where
  frame : ℕ → Frame r X z
  origin : initial (frame 0)
  final : frame n = lastFrame
  restricted : ℕ → Law
  bare : restricted 0 = (frame 0).bareLaw
  law : restricted n = lastLaw
  path : ℕ → Sample
  y : ℕ → ℝ
  start : path 0 = s
  stop : path n = t
  last : y n = F
  steps : ∀ i, i < n → ∃ e : Tick k P z,
    path i = e.before ∧ path (i+1) = e.after ∧ e.s.output = y (i+1) ∧
    2*y (i+1) ≤ y i ∧ (i+1 = n → e.v.massCost = μ) ∧
    ∃ v : Passage r X z ρ, v.first = frame i ∧ v.last = frame (i+1) ∧ v.realizes e.a ∧
      v.inLaw = restricted i ∧ v.outLaw = restricted (i+1)
  initialAction : (frame 0).wilsonAction

namespace Route

def zero (h : initial d) (g : d.wilsonAction) : Route ρ initial P 0 s s F μ d d.bareLaw :=
  ⟨fun _ => d,h,rfl,fun _ => d.bareLaw,rfl,rfl,fun _ => s,fun _ => F,rfl,rfl,rfl,(fun i h => by omega),g⟩

variable (v : Route ρ initial P n s t β μ d J)

include v in
theorem append (q : 2*F ≤ β) (e : Tick k P z)
    (a : e.before = t) (b : e.after = u) (f : e.s.output = F) (m : e.v.massCost = ν)
    (j : Passage r X z ρ) (prev : j.first = d) (all : j.realizes e.a) (law : j.inLaw = J) :
    Nonempty (Route ρ initial P (n+1) s u F ν j.last j.outLaw) := by
  refine ⟨⟨fun i => if i ≤ n then v.frame i else j.last,?_,?_,
    fun i => if i ≤ n then v.restricted i else j.outLaw,?_,?_,
    fun i => if i ≤ n then v.path i else u,fun i => if i ≤ n then v.y i else F,
    ?_,?_,?_,?_,by simpa using v.initialAction⟩⟩
  · simpa using v.origin
  · simp
  · simpa using v.bare
  · simp
  · simpa using v.start
  · simp
  · simp
  intro i h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | l
  · refine ⟨e,?_,?_,?_,?_,fun _ => m,j,?_,?_,all,?_,?_⟩ <;>
      simp [v.stop,a,b,f,v.last,q,prev,v.final,v.law,law]
  obtain ⟨d,h₁,h₂,h₃,h₄,_,j₀,v₁,v₂,same,in₀,out₀⟩ := v.steps i l
  refine ⟨d,?_,?_,?_,?_,(fun r => by omega),j₀,?_,?_,same,?_,?_⟩
  · rwa [if_pos l.le]
  · rwa [if_pos (show i+1 ≤ n from l)]
  · rwa [if_pos (show i+1 ≤ n from l)]
  · rw [if_pos (show i+1 ≤ n from l),if_pos l.le]
    exact h₄
  · rwa [if_pos l.le]
  · rwa [if_pos (show i+1 ≤ n from l)]
  · rwa [if_pos l.le]
  rwa [if_pos (show i+1 ≤ n from l)]

#print axioms append
end Route
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
