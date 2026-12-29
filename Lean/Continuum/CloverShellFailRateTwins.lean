import CloverShellFailRateLength
/-! Project ordered pairs of refinements onto arbitrary moving parent meshes. The two estimates are uniform over all depths and nearest reference ties. -/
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

structure Twins (l : ℕ+) where
  base : Mesh 1
  n : ℕ
  m : ℕ
  q : Mesh 1
  s : Mesh 1
  old : Refines l n base q
  fresh : Refines l m base s
  order : n ≤ m

lemma twins_uniform {P : Mesh 1 → Mesh 1 → Prop}
    (h : ∀ᶠ t : Twins l in comap Twins.base (approach thermalNode L), P t.q t.s) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ n m : ℕ, n ≤ m →
      ∀ q s, Refines l n o q → Refines l m o s → P q s := by
  obtain ⟨U,a,b⟩ := mem_comap.mp h
  filter_upwards [a] with o v n m y q s w z
  have t : (⟨o,n,m,q,s,w,z,y⟩ : Twins l) ∈ Twins.base ⁻¹' U := v
  exact b t

theorem Regime.uniform (r : Regime p m₀ ρ) (w : L ∈ sizes)
    (g : Inside p ρ j L) (hn : 0 < n) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ b m : ℕ, b ≤ m →
      ∀ q s, Refines l b o q → Refines l m o s →
        DiagonalBound p m₀ ρ j q s ∧ ProductsBound p m₀ ρ j n q s := by
  let G := comap (Twins.base (l:=l)) (approach thermalNode L)
  have x : Tendsto Twins.base G (approach thermalNode L) := tendsto_comap
  have y := refine_limit (R₂:=Twins.q) (d:=Twins.n) x (Eventually.of_forall Twins.old)
  have z := refine_limit (R₂:=Twins.s) (d:=Twins.m) x (Eventually.of_forall Twins.fresh)
  have e : ∀ᶠ t in G, t.s.a ≤ t.q.a := Eventually.of_forall fun t =>
    t.old.finer t.fresh t.order
  exact twins_uniform ((r.diagonal w y z e g).and (r.products w y z e g hn))

end MarkFlow

end YMCS.Marked.Shell
end
