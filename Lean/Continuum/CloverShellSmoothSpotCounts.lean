import CloverShellSmoothProgression
/-! For time-separated configurations, convergence at fixed dyadic time counts suffices for all time counts. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
variable (S T A E : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L))
variable {x : Mesh 1 → Fin n → ℕ} {y : Mesh 1 → Fin n → Index}

def SpotCounts (m l : ℕ) (p : Fin n → Label) (x : Mesh 1 → Fin n → ℕ)
    (y : Mesh 1 → Fin n → Index) (z : ℂ) :=
  ∀ W : Arm (id : Mesh 1 → Mesh 1) (approach thermalNode L), W.size = S.size →
    (∀ q, m ∣ W.len q) → (∀ᶠ q in approach thermalNode L, Margin W T q (x q) (y q)) →
      Tendsto (fun q => localRead l p (spotGrid W A E q (x q) (y q))) (approach thermalNode L) (𝓝 z)

lemma spot_drop {l : ℕ} {p : Fin n → Label} {z : ℂ}
    (v : SpotCounts S T A E (m*2) l p x y z) : SpotCounts S T A E m l p x y z := by
  intro W w u e
  simp only [spot_read]
  have h := odd_recovery (flat_products W T A E l m p e) (z:=z) (by
    intro j
    have a := v (liftArm W m j) ((lift_size W m j).trans w) (lift_divides W m j u)
      (e.mono fun q t => margin_advance W T _ _ q t)
    simp only [spot_read] at a
    exact a) 0
  simpa only [zero_mul,add_zero] using h

theorem spot_dyadic {l : ℕ} {p : Fin n → Label} {z : ℂ} (d : ℕ)
    (v : SpotCounts S T A E (2^d) l p x y z) : SpotCounts S T A E 1 l p x y z := by
  induction d with
  | zero => exact v
  | succ d ih =>
    rw [pow_succ] at v
    exact ih (spot_drop S T A E v)
end Unpaired

end YMCS.Marked.Shell
end
