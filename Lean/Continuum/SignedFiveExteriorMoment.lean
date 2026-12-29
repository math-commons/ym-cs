import SignedFiveInsertAll
/-! The unnormalized restrictions retain the original signed denominator. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

def outerMoment (β : ℝ) (k : ℤ) (t : ℝ) (F : Field N → ℂ) :=
  signedEvent (exterior N t) (fun U => density β k U * F U) / Z N β k

def innerMoment (β : ℝ) (k : ℤ) (t : ℝ) (F : Field N → ℂ) :=
  (∫ U in Laws.flatSet N t, density β k U * F U ∂prior N) / Z N β k

lemma moment_split (v : Integrable (fun U => density β k U * F U) (prior N)) (t : ℝ) :
    Torus.expectation β k F - innerMoment β k t F = outerMoment β k t F := by
  rw [Torus.expectation,innerMoment,outerMoment,← sub_div,signed_last t v]

lemma signal_grow (b : 2 ≤ w) (t : ℝ) : Signal w t (anyFace t) := by
  refine ⟨?_,(any_signal t).fire⟩
  intro U V e
  exact (any_signal t).local_time _ _ (fun x i h g =>
    e x i (by omega) (fun a => by have := g a; omega))

lemma inserted_outer (q : Mesh 1) (k : ℤ) (b : 0 ≤ t) (v : Site q.sides → Probe)
    (E : Finset (Site q.sides)) :
    outerMoment (beta 1 q.a) k t (inserted E v) =
      accompanied q k (allSignals q.sides t) v E ∅ ∅ -
      accompanied q k (allSignals q.sides t) v E ∅ univ := by
  rw [← moment_split (inserted_integrable _ _ _ _)]
  congr 1
  · rw [accompanied_value]
    simp only [siteProd,prod_empty,one_mul]
    rfl
  rw [innerMoment,← integral_indicator (Laws.visible _ _),accompanied,sieveLaw,tally]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  by_cases e : flat t U <;> simp [at_all_faces U b,Laws.flatSet,e]

theorem inserted_global (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (y : 0 < c)
    (e : 2 ≤ w) (j m : ℕ) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, ∀ (v : Site q.sides → Probe) (t : ℝ),
      c*MarkFlow.radius (beta 1 q.a/l) ≤ t →
        ∀ E : Finset (Site q.sides), E.card ≤ m → (∀ i ∈ E, block (w-1) 2 (v i)) →
          ‖outerMoment (beta 1 q.a) k t (inserted E v)‖ ≤ q.a^(j+1) := by
  filter_upwards [all_weighted k h p y (show 0 < w by omega) j m] with q z v t a E r₀ b
  have i := (mul_nonneg y.le (MarkFlow.radius_nn (div_pos (beta_pos q) p))).trans a
  rw [inserted_outer _ _ i]
  exact z _ _ _ a (fun _ => signal_grow e t) E r₀ b _

end YMCS.Marked.Shell.LocalPhase
end
