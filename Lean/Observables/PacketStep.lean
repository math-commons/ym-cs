import PacketPrice

/-!
# Conditional factorization using a common chart and a single update for each field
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


inductive TaggedAt (Q : Comparison.Cut l M) (s : ℝ) (J : Laws (Cells.fine l M))
    (Y₀ : Field M) (φ : Fin n → Field (Cells.fine l M) → ℂ)
    (w : Fin n → ℝ) (d : ℝ) : Prop where
  | absent (z : Q.applyK s J.a Y₀ = 0)
      (null : ∀ f : Field (Cells.fine l M) → ℂ, Bounded f → GaugeFixed f →
        markedPush Q s J f Y₀ = 0) : TaggedAt Q s J Y₀ φ w d
  | chart {ι Λ E Y : Type} [LinearOrder ι] [Fintype ι] [Countable Λ]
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
      (size : ∀ i, ‖c i‖ ≤ 1)
      (decay : d ≤ σ*R)
      (pull : OnPacket Q s J Y₀ φ w (Conditioned.product (ι:=ι) μ (P.δ/P.t))
        (TiltProduct.law (Conditioned.product μ (P.δ/P.t)) (TagMoment.density V P tag v))
        (fun i X => TagMoment.F V P tag v i X + c i)) :
      TaggedAt Q s J Y₀ φ w d

def ConditionalStep (Q : Comparison.Cut l M) (s r : ℝ) (J : Laws (Cells.fine l M))
    (φ : Fin n → Field (Cells.fine l M) → ℂ) (ψ : Fin n → Field M → ℂ)
    (w : Fin n → ℝ) (d : ℝ) :=
  ∀ Y : Field M, Forest.flat r Y → Singles Q s J Y φ ψ ∧ TaggedAt Q s J Y φ w d

theorem ConditionalStep.factor (p : ConditionalStep Q s r J₀ φ ψ w d)
    (e : Incoming φ w) (u : ∀ i, 0 ≤ w i) (T : Finset (Fin n)) :
    FiberGap Q s r ((∏ i ∈ T, w i)*(packetPrice n*exp (-d))) J₀ (sampleWord φ T) (sampleWord ψ T) := by
  intro Y₀ t
  obtain ⟨a,h⟩ := p Y₀ t
  cases h with
  | absent z null =>
    obtain ⟨b,k⟩ := e.word u T
    have g := null _ ⟨b.1,_,prod_nonneg (fun i _ => u i),b.2⟩ k
    simp [z,g]
  | chart μ V P j tag v c loc diam σ R dim row slack hit space hs hr bound size decay pull =>
    exact pull.factor e u a T
      ((high_packet μ V P j tag v c loc diam σ R dim row slack hit space hs hr bound size T).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg decay)) (packet_pos _)))

#print axioms ConditionalStep.factor

end YMCS.Marked.XJ.Match.Compatible
