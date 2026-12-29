import LoopTimeDiagonal
/-!
# Finite tests equivalent to at least one nontrivial gapped Wilson limit
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open Transfer CommonTime
namespace Grid
variable {G : Grid ℕ} {l : ℕ} {z : ℕ → ℤ} {μ : ℝ} {S : Data}

def Joint (G : Grid ℕ) (l : ℕ) (z : ℕ → ℤ) (μ : ℝ) : Prop :=
  ∃ (v : TestWord) (c : ℝ), 0 < c ∧ ∀ (F : Finset TestWord) (m : ℕ),
    ∃ᶠ j in atTop, c ≤ G.bent l z v 2 j ∧ ∃ n : ℕ, m ≤ n ∧
      ∀ w ∈ F, G.OpenAt z w n j ∧ G.bent l z w n j ≤ 2 * Real.exp (-μ)^n

def GappedLimit (G : Grid ℕ) (l : ℕ) (μ : ℝ) : Prop :=
  ∃ (φ : ℕ → ℕ) (Q : ProbabilityMeasure TraceBox) (S : Data)
    (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (A : Model S H), Converges G.beta l G.loops φ Q ∧
      (G.along φ).HasLimit atTop l S ∧ Active (reduced A.flow) ∧ Gap (reduced A.flow) μ

theorem Joint.reconstruct (d : G.Grows atTop) (h : G.At atTop z 1) (p : 0 < μ)
    (b : G.Joint l z μ) : G.GappedLimit l μ := by
  obtain ⟨v,c,a,u⟩ := b
  obtain ⟨φ,r,S,Q,k,y,g,e⟩ := choose_rows d l (fun n => u (tests n) n)
  obtain ⟨H,i,j,f,⟨A⟩⟩ := g.euclidean.reconstruct
  have t := h.along k.1.tendsto_atTop
  refine ⟨φ,Q,S,H,i,j,f,A,k,g,(A.seen_active g t).mpr ⟨v,c,a,?_⟩,(A.late_gap g t p).mpr ?_⟩
  · exact (Eventually.of_forall (fun n => (e n).1)).frequently
  intro w
  refine ⟨2,fun m => Eventually.frequently ?_⟩
  filter_upwards [y.tendsto_atTop.eventually (tests_exhaust w),
    y.tendsto_atTop.eventually (eventually_ge_atTop m)] with n k₁ k₂
  obtain ⟨s,f₁,f₂⟩ := (e n).2
  exact ⟨s,k₂.trans f₁,f₂ w k₁⟩

theorem GappedLimit.finite (h : G.At atTop z 1) (p : 0 < μ)
    (b : G.GappedLimit l μ) : G.Joint l z μ := by
  obtain ⟨φ,_,S,H,i,j,f,A,k,g,x,y⟩ := b
  obtain ⟨v,a⟩ := A.signal_iff.mp x
  obtain ⟨c,u,b⟩ := exists_between a
  have t := h.along k.1.tendsto_atTop
  refine ⟨v,c,u,fun F m => k.1.tendsto_atTop.frequently (Eventually.frequently ?_)⟩
  have e (w : TestWord) := A.sharp_bend p y w m
  have q (w : TestWord) := (g.bent t w m).eventually_lt_const ((e w).trans_lt
    (show Real.exp (-μ)^m < 2 * Real.exp (-μ)^m by
      linarith only [pow_pos (Real.exp_pos (-μ)) m]))
  have r : ∀ᶠ n in atTop, ∀ w ∈ F, G.OpenAt z w m (φ n) ∧
      G.bent l z w m (φ n) ≤ 2 * Real.exp (-μ)^m := by
    refine (eventually_all_finset F).mpr fun w _ => ?_
    filter_upwards [q w,g.grows.openAt t w m] with n z₁ z₂
    exact ⟨z₂,z₁.le⟩
  filter_upwards [r,(g.bent t v 2).eventually_const_lt b] with n h₁ h₂
  exact ⟨h₂.le,m,le_rfl,h₁⟩

theorem joint_iff (d : G.Grows atTop) (h : G.At atTop z 1) (p : 0 < μ) :
    G.Joint l z μ ↔ G.GappedLimit l μ :=
  ⟨Joint.reconstruct d h p,GappedLimit.finite h p⟩

theorem joint_ticks (d : G.Grows atTop) (p : 0 < μ) :
    G.Joint l (fun j => G.ticks j 1) μ ↔ G.GappedLimit l μ :=
  joint_iff d (d.tick zero_lt_one) p

end Grid

#print axioms Grid.Joint.reconstruct
#print axioms Grid.GappedLimit.finite
#print axioms Grid.joint_iff
#print axioms Grid.joint_ticks

end YMCS.Torus.WilsonLoop.Time
