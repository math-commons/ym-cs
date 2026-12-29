import FreePropagator
import WeightedWilson

open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree
noncomputable section
variable {N : Shape}

open YMCS.Ward.Path YMCS.RootCount YMCS.AbsoluteSeries YMCS.KernelRows
open YMCS.SpectralRows YMCS.SpatialCost Real
open YMCS.RowSubstitution YMCS.Evaluation YMCS.AbsoluteComposition
open YMCS.MeanSeries
variable {J : Type} {r ρ : ℝ}

def edge (ρ : ℝ) (u : Axis → ℝ) : SU :=
  ⟨NormedSpace.exp (Vacuum.algebra (fun i => ρ*u i)),compact _⟩

def aim (b : Bool) (U : SU) := if b then U⁻¹ else U

def edgeDiff (ρ : ℝ) (b : Bool) (c d : Color) (u : Axis → ℝ) :=
  (aim b (edge ρ u)).val c d - (1:Block) c d

def symbol (ρ : ℝ) (b : Bool) : Two (A (Axis →₀ ℕ)) :=
  if b then NormedSpace.exp (-generator id ρ) else NormedSpace.exp (generator id ρ)

def segment (ρ : ℝ) (b : Bool) (c d : Color) :=
  symbol ρ b c d - (1 : Two (A (Axis →₀ ℕ))) c d

lemma near_symbol (hp : 0 ≤ ρ) (hs : ρ ≤ 1/4) (b : Bool) (c d : Color) :
    ‖segment ρ b c d‖ ≤ 8*ρ := by
  have a : Near (symbol ρ b) (4*(2*ρ)) := by
    rw [symbol]
    split
    · exact exp_near _ (by intro i j; rw [Matrix.neg_apply,norm_neg]; exact gen_bound id hp i j)
        (by linarith)
    · exact exp_near _ (gen_bound id hp) (by linarith)
  exact (a c d).trans (by linarith)

lemma symbol_read (ρ : ℝ) (b : Bool) (u : Axis → ℝ) (hu : ∀ i, |u i| ≤ 1) :
    read (unitPoint u hu) (symbol ρ b) = (aim b (edge ρ u)).val := by
  unfold symbol aim
  split
  · exact neg_exp (by rw [gen_eval]; rfl)
  · rw [read_exp,gen_eval]; rfl

lemma segment_local (ρ : ℝ) (b : Bool) (c d : Color) (x : Site N) :
    Local (segment ρ b c d) (fun _ => locate x) (locate x) 0 (edgeDiff ρ b c d) := by
  constructor
  · intro u hu
    rw [segment,map_sub,edgeDiff]
    exact congrArg₂ (· - ·) (congrArg (fun U : Block => U c d) (symbol_read ρ b u hu))
      (congrArg (fun U : Block => U c d) (read_one (unitPoint u hu)))
  · intro u v h
    rw [show u = v from funext fun i => h i (by simp)]

abbrev Input (N : Shape) (J : Type) := Site N × Axis → Axis → A (J →₀ ℕ)
variable (p : J → Point N 1) (hr : 0 ≤ r)

def Fits (T : Input N J) (m : ℝ) :=
  ∀ e i, cost (w p hr {locate e.1}) (T e i) ≤ m

def part (T : Input N J) (ρ : ℝ) (b : Bool) (e : Site N × Axis) (c d : Color) :=
  place (fun _ => locate e.1) (locate e.1) 0 (segment ρ b c d) (T e)

lemma part_bounds (hp : 0 ≤ ρ) (hs : ρ ≤ 1/4) (T : Input N J) (ht : Fits p hr T 1)
    (b : Bool) (e : Site N × Axis) (c d : Color) :
    cost (w p hr {locate e.1}) (part T ρ b e c d) ≤ 8 * ρ ∧
    (∀ (v : Value (J →₀ ℕ)) (u : Axis → ℝ), (∀ i, |u i| ≤ 1) →
      (∀ i, evaluate v (T e i) = (u i:ℂ)) → evaluate v (part T ρ b e c d) = edgeDiff ρ b c d u) ∧
    ∀ (S : Input N J) (ε : ℝ), 0 ≤ ε → Fits p hr S (1/2) →
      Fits p hr (S-T) ε →
      cost (w p hr {locate e.1}) (part S ρ b e c d - part T ρ b e c d) ≤ 8*ρ*(2*ε) := by
  have h := local_row p hr le_rfl (near_symbol hp hs b c d) (segment_local ρ b c d e.1) (ht e)
  simp only [mul_zero,Real.exp_zero,one_mul] at h
  exact ⟨h.1,h.2.1,fun S ε he j k => h.2.2 (S e) ε he (j e) (k e)⟩


end
end YMCS.Torus.WilsonFree
