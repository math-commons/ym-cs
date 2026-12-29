import SheetScale
import SheetSpacing
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Bridge.Chart ShortTrace
variable {a : ℕ → ℝ} {w : ℕ → ℝ} {f h : Period → ℝ} {x y t : ℝ} {m : ℕ}
variable {U V W : Set ℝ}

open Vacuum.Slice.Continuation.Combined.Axial RegularCover
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Forest (count)
variable {τ F d γ σ D B V A : ℝ} {n : ℕ} {M : Shape} {r : Recipe l τ k}

variable {S : ℕ → ℝ} {N φ : ℕ → ℕ} {I : ℕ → Shape}

set_option maxHeartbeats 900000 in
lemma Profile.lift (v : Profile a w 4 k f) (p : L ∈ sizes)
    (d : ∀ i, 0 < S i) (u : Tendsto S atTop atTop)
    (e : ∀ i, a (φ i) = (S i*l.val^(N i))⁻¹)
    (z : Tendsto (fun i => sides (S i)⁻¹ (I i)) atTop (𝓝 L)) :
    Tendsto (fun i => normalized (beta 4 (a (φ i))) k (w (φ i)) (inputGrid l (N i) (I i)))
      atTop (𝓝 (f L)) := by
  have b : Tendsto (fun i => sides (a (φ i)) (inputGrid l (N i) (I i))) atTop (𝓝 L) :=
    z.congr fun i => (input_sides l _ _ _ (e i)).symm
  have g : Tendsto (fun i => (φ i,inputGrid l (N i) (I i))) atTop (boxes a L) :=
    tendsto_comap_iff.mpr ((bare_spacing d u e).prodMk_nhds b)
  have z := (v.2 L p).2.comp g
  simpa only [Function.comp_def,delivered] using z

def defect (f : Period → ℝ) (t x y : ℝ) :=
  2 * f (cell t x y) - f (cell (2*t) x y)

lemma Profile.cover (v : Profile a w 4 k f) (q : 0 < t) (j : 0 < x) (c : 0 < y)
    (d : ∀ i, 0 < S i) (u : Tendsto S atTop atTop)
    (e : ∀ i, a (φ i) = (S i*l.val^(N i))⁻¹) :
    Tendsto (fun i => actualBill l k (S i) (atStop t x y (S i)) (N i))
      atTop (𝓝 (defect f t x y)) := by
  have h := follows_mesh (cell_live q j c)
  have a := v.lift (cell_live q j c) (I := fun i => atStop t x y (S i)) d u e
    (h _ (fun i => inv_pos.mpr (d i)) (stop_spacing u))
  have b := v.lift (cell_live (by positivity : 0 < 2*t) j c)
    (I := fun i => twiceTime (atStop t x y (S i))) d u e
    (h.double _ (fun i => inv_pos.mpr (d i)) (stop_spacing u))
  exact ((a.const_mul 2).sub b).congr
    fun i => (normalized_sheet (d i) (e i) k _ _).symm

end
end YMCS.Torus.ObservationGrid
