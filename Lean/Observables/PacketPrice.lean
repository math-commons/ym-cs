import PacketChart

/-!
# One conditional estimate from high-mode coefficients with tag locations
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


def packetPrice (n : ℕ) : ℝ := exp 1 ^ n * (2*n*exp 1 ^ n)

lemma packet_pos (n : ℕ) : 0 ≤ packetPrice n := by unfold packetPrice; positivity

lemma packet_bound (T : Finset (Fin n)) (q : 0 ≤ x) (h : x ≤ 1) (y : ℝ) :
    exp 1 ^ T.card * (2*T.card*(exp (-y)*x)*exp x ^ T.card) ≤ packetPrice n * exp (-y) := by
  have b : T.card ≤ n := (card_le_univ T).trans_eq (Fintype.card_fin _)
  have c := pow_le_pow_right₀ (one_le_exp zero_le_one) b
  have w := (pow_le_pow_left₀ (exp_pos x).le (exp_le_exp.mpr h) T.card).trans c
  have a : (T.card:ℝ) ≤ n := by exact_mod_cast b
  calc
    _ ≤ exp 1 ^ n * (2*n*(exp (-y)*1)*exp 1 ^ n) := by gcongr
    _ = _ := by unfold packetPrice; ring

theorem high_packet {ι Λ E Y : Type} [LinearOrder ι] [Fintype ι] [Countable Λ]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq Y] [PseudoMetricSpace Y]
    (μ : Measure E) [μ.IsAddHaarMeasure] (V : Vertices.Input ι Λ E ℂ)
    (P : Vertices.Parameters) (j : Fin n ↪ ι) (tag : Λ → Option (Fin n))
    (v : Λ → ℂ) (c : Fin n → ℂ) (loc : ι → Y) (diam : Λ → ℝ)
    (σ R : ℝ) (dim : Module.finrank ℝ E = 3)
    (row : CountableRows.Row V P) (slack : P.t < P.u)
    (hit : TagMoment.Support V j tag)
    (space : TagStep.Spacing V.S j loc diam R) (hs : 0 ≤ σ) (hr : 0 ≤ R)
    (bound : ∀ a, ‖v a‖ * Real.exp (σ*diam a) ≤ 1)
    (size : ∀ i, ‖c i‖ ≤ 1) (T : Finset (Fin n)) :
    let ν := Conditioned.product (ι:=ι) μ (P.δ/P.t)
    let Z := TiltProduct.law ν (TagMoment.density V P tag v)
    let L := fun i X => TagMoment.F V P tag v i X + c i
    ‖(∫ X, Z X * ∏ i ∈ T, L i X ∂ν) - ∏ i ∈ T, ∫ X, Z X * L i X ∂ν‖ ≤
      packetPrice n * exp (-(σ*R)) := by
  have x := P.tp.trans slack
  exact (TagMoment.moments V P j tag v row μ dim slack hit space hs hr bound T c size).trans
    (packet_bound T (sq_nonneg _) (pow_le_one₀ (div_nonneg P.tp.le x.le)
      ((div_le_one x).mpr slack.le)) _)

#print axioms packet_pos
#print axioms packet_bound
#print axioms high_packet

end YMCS.Marked.XJ.Match.Compatible
