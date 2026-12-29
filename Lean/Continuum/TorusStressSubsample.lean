import TorusStressEntries
/-! The ordered finite list is uniquely determined by moments at times two and later. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}
variable {A Z : ι → ℕ → ℝ} {F : ℕ → ℝ} {n : ℕ}

def sampledPower (X : ℕ → ℝ) (n : ℕ) := fun i => X i ^ n

lemma TwoStep.sampled (h : TwoStep F X) (p : 2 ≤ n) :
    Padded (fun r => exp (F (n*r))) (sampledPower X n) := by
  refine ⟨fun i => pow_nonneg (h.1 i) _,fun i j e => pow_le_pow_left₀ (h.1 j) (h.2.1 e) _,?_⟩
  intro r v
  have g := p.trans (Nat.le_mul_of_pos_right n v)
  simpa only [sampledPower,pow_mul] using h.2.2 _ g

lemma padded_unique {Y : ℕ → ℝ} (a : Padded F X) (b : Padded F Y) : X = Y := by
  have w : Moves (atTop : Filter ℕ) (fun _ => X) (fun _ => F) Y F :=
    ⟨b,.of_forall fun _ => a,fun _ _ => tendsto_const_nhds⟩
  exact funext fun j => tendsto_nhds_unique tendsto_const_nhds (w.entry j)

theorem TwoStep.unique {Y : ℕ → ℝ} (a : TwoStep F X) (b : TwoStep F Y) : X = Y := by
  have w := padded_unique (a.sampled (le_refl 2)) (b.sampled (le_refl 2))
  funext j
  have e : X j ^ 2 = Y j ^ 2 := congrFun w j
  nlinarith [a.1 j,b.1 j]

end YMCS.Marked.Stress
end
