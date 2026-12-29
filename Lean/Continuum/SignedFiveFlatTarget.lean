import SignedFiveFlatFirst
import SignedFiveCriterion
/-! The project target is equivalent to the same construction with a global small-field restriction. -/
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


variable {n j : ℕ} {v u B C l c t : ℝ} {q : Mesh 1}
variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}
variable {J : (Field N → ℂ) → ℂ}

def coreFirst (k : ℤ) (l c : ℝ) (q : Mesh 1) :=
  flatFirst k (c * MarkFlow.radius (beta 1 q.a/l)) q

def coreWord (k : ℤ) (p : Fin n → Label) (l c : ℝ) (o : Observation 1 n) :=
  flatWord k p (c * MarkFlow.radius (beta 1 o.grid.a/l)) o

theorem core_first_limit (k : ℤ) (h : L ∈ sizes) (p : 0 < l) (d : 0 < c) :
    Tendsto (fun o => coreFirst k l c o - firstReal k o)
      (approach thermalNode L) (𝓝 0) := by
  apply squeeze_zero_norm' _ (spacing L)
  filter_upwards [flat_first_rate k h p d 0] with o a
  simpa only [Real.norm_eq_abs,coreFirst,zero_add,pow_one] using a _ le_rfl

theorem core_word_limit (k : ℤ) {X : Samples n} (h : X.1 ∈ sizes)
    (w : 0 < n) (p : 0 < l) (d : 0 < c) (P : Fin n → Label) :
    Tendsto (fun o => coreWord k P l c o - localRead k P o)
      (approach fieldNode X) (𝓝 0) := by
  apply squeeze_zero_norm' _ ((spacing _).comp (grid_tends X))
  filter_upwards [(grid_tends X).eventually (flat_word_rate k h w p d 0)] with o g
  simpa only [Function.comp_apply,coreWord,zero_add,pow_one] using g o rfl P _ le_rfl

theorem core_first_iff (k : ℤ) (p : 0 < l) (d : 0 < c) :
    FirstEstimate k ↔ ∀ L ∈ sizes, ∃ z : ℝ,
      Tendsto (coreFirst k l c) (approach thermalNode L) (𝓝 z) := by
  constructor
  · intro h L b
    obtain ⟨z,t⟩ := h L b
    have w := (core_first_limit k b p d).add t
    simp only [sub_add_cancel,zero_add] at w
    exact ⟨z,w⟩
  intro h L b
  obtain ⟨z,t⟩ := h L b
  have w := t.sub (core_first_limit k b p d)
  simp only [sub_sub_cancel,sub_zero] at w
  exact ⟨z,w⟩

variable {g R : ℝ}

theorem core_words_iff (k : ℤ) (p : 0 < l) (d : 0 < c) :
    SeparatedProducts k ↔
    ∀ n : ℕ, 2 ≤ n → ∀ P : Fin n → Label, Settles (coreWord k P l c) := by
  constructor
  · intro h n w P X x
    obtain ⟨z,t⟩ := h n w P X x
    have y := (core_word_limit k (X:=X) x.1 (by omega) p d P).add t
    simp only [sub_add_cancel,zero_add] at y
    exact ⟨z,y⟩
  intro h n w P X x
  obtain ⟨z,t⟩ := h n w P X x
  have y := t.sub (core_word_limit k (X:=X) x.1 (by omega) p d P)
  simp only [sub_sub_cancel,sub_zero] at y
  exact ⟨z,y⟩

theorem fixed_flat (k : ℤ) (hg : 0 < g) (hR : 0 < R) (p : 0 < l) (d : 0 < c) :
    FixedTorusLimit g k R ↔
      (∀ L ∈ sizes, ∃ z : ℝ,
        Tendsto (coreFirst k.natAbs l c) (approach thermalNode L) (𝓝 z)) ∧
      (∀ n : ℕ, 2 ≤ n → ∀ P : Fin n → Label, Settles (coreWord k.natAbs P l c)) := by
  rw [reduced_abs k hg hR,core_first_iff _ p d,core_words_iff _ p d]

end YMCS.Marked.Shell.LocalPhase
end
