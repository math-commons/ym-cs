import BellLaw
/-!
# A single refinement and limiting heat capacity for all fixed physical tori
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

def AllLimits (k : ℤ) (b : ℕ → ℝ) (s : ℝ) : Prop :=
  Tendsto b atTop atTop ∧ ∀ (W : ℕ → Shape) (L : Period), Family atTop W b L →
    Tendsto (fun i => heat (W i) k (b i)) atTop (𝓝 s) ∧ Law atTop W k b s ∧
    ∀ t : ℝ, ∀ᶠ i in atTop, ∀ z : ℂ, ‖z-b i‖ ≤ t*natural (W i) (b i) → complexZ (W i) z k ≠ 0

lemma raised_top {r : ℝ → ℝ} (h : ∀ β, r β ∈ Set.Icc 1 (1+w)) (p : Tendsto b lmt atTop) :
    Tendsto (fun i => b i*r (b i)) lmt atTop := by
  refine tendsto_atTop_mono' _ ?_ p
  filter_upwards [p.eventually (eventually_ge_atTop 0)] with i v
  exact le_mul_of_one_le_right v (h _).1

theorem common_limit (k : ℤ) (e : 0 < w) (h : w ≤ 1) {b : ℕ → ℝ} (p : Tendsto b atTop atTop) :
    ∃ (r : ℝ → ℝ) (φ : ℕ → ℕ) (s : ℝ), (∀ β, r β ∈ Set.Icc 1 (1+w)) ∧ StrictMono φ ∧
      0 ≤ s ∧ AllLimits k (fun i => b (φ i)*r (b (φ i))) s := by
  obtain ⟨a,r,m,f,v⟩ := calibrate k e h
  have q := provide (raised_top f p) unit_live
  have c := v p q
  obtain ⟨s,j,φ,u,g⟩ := isCompact_Icc.tendsto_subseq' (c.bounded m q).frequently
  have d := p.comp u.tendsto_atTop
  have y := raised_top f d
  refine ⟨r,φ,s,f,u,j.1,y,?_⟩
  intro W L z
  have t := provide y unit_live
  have o := v d z
  have i := ((v d t).compare o m t z).add g
  rw [zero_add] at i
  have l : Tendsto (fun n => heat (W n) k (b (φ n)*r (b (φ n)))) atTop (𝓝 s) :=
    i.congr fun _ => sub_add_cancel _ _
  exact ⟨l,o.law m z l,o.zeros m z⟩

#print axioms raised_top
#print axioms common_limit
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
