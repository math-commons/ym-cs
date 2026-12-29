import CloverShellFailRateMesh
/-! Choose a positive physical volume window for every prescribed number of initial layers and all arities. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}

lemma Regime.radius (r : Regime p m₀ ρ) (j : ℕ) (v : 0 < V) :
    ∃ W : ℝ, 0 < W ∧ ∀ L ∈ sizes, boxRatio L < W → boxRatio L < V ∧ Inside p ρ j L := by
  have g := early_pos l r.saving j
  have y : 0 < 1 + |15*p.transport| := by positivity
  refine ⟨min V (earlyRate l ρ j / (1 + |15*p.transport|)),lt_min v (div_pos g y),
    fun L b t => ⟨t.trans_le (min_le_left _ _),?_⟩⟩
  have a : 0 ≤ boxRatio L := div_nonneg
    (prod_nonneg (fun i _ => (b i).le)) (by norm_num)
  have u := (lt_div_iff₀ y).mp (t.trans_le (min_le_right _ _))
  rw [mul_comm] at u
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (by linarith [le_abs_self (15*p.transport)] : 15*p.transport ≤ 1 + |15*p.transport|) a) u

def TestedAt (p : Setup l τ k) (m₀ : ℕ+) (ρ : ℝ) (j n : ℕ) (o : Mesh 1) :=
  ComparisonsAt p m₀ ρ o ∧ ∀ b m : ℕ, b ≤ m →
    ∀ q s, Refines l b o q → Refines l m o s →
      DiagonalBound p m₀ ρ j q s ∧ ProductsBound p m₀ ρ j n q s

theorem signed_prefix (ht : 0 < τ) :
    ∃ L₀ : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L₀ < l.val →
      ∀ k : ℤ, ∃ (r : Recipe l τ k) (m₀ : ℕ+) (ρ : ℝ),
        Regime r.setup m₀ ρ ∧ ∀ j : ℕ, ∃ W : ℝ, 0 < W ∧ ∀ L ∈ sizes,
          boxRatio L < W → ∀ n : ℕ, 0 < n →
            ∀ᶠ o : Mesh 1 in approach thermalNode L, TestedAt r.setup m₀ ρ j n o := by
  obtain ⟨L₀,h⟩ := signed_mesh ht
  refine ⟨L₀,fun l a b t k => ?_⟩
  obtain ⟨r,m₀,ρ,V,reg,v,w⟩ := h l a b t k
  refine ⟨r,m₀,ρ,reg,fun j => ?_⟩
  obtain ⟨W,f,pay⟩ := reg.radius j v
  refine ⟨W,f,fun L z y n u => ?_⟩
  obtain ⟨g,d⟩ := pay L z y
  exact (w L z g).and (reg.uniform z d u)

end MarkFlow

end YMCS.Marked.Shell
end
