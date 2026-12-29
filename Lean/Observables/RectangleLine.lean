import RectangleDensity

/-!
# Continuing a zero from moving spatial widths
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.OneSquare.Rectangle
open Torus Torus.ShortTrace
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}
variable {s b h T L : ℝ} {f g : ℝ → ℝ} {X : ℕ → ℝ}
variable {ι : Type} {U : Ultrafilter ι}


open Slab LimitRank Torus.ObservationGrid
open YMCS.Marked
variable {P : Period → ℝ} {k : ℤ} {g₂ S z M : ℝ} {l d : ℕ}

variable {N V u B : ℝ} {w : ℕ → ℝ}
variable {m : ℕ}

open Slab.AlongTime.Pressure
open LimitRank (dens)
variable {A D H K a c : ℝ} {G : ι → Box} {v v' : ι → ℝ}

lemma dilation (w : HeatList f X) (b : 0 < K) :
    HeatList (fun t => f (t*K)) (fun j => (X j)^K) := by
  refine ⟨fun j => rpow_nonneg (w.1 _) _, fun i j e =>
    rpow_le_rpow (w.1 j) (w.2.1 e) b.le,?_⟩
  intro t i
  simp_rw [← rpow_mul (w.1 _),mul_comm K t]
  exact w.2.2 _ (mul_pos i b)

lemma wedge_dilate (f : ℝ → ℝ) (K t : ℝ) (p : ℕ) :
    wedge (fun s => f (s*K)) p t = wedge f p (t*K) := by
  simp only [wedge,mul_assoc]

def Vanish (U : Ultrafilter ι) (G : ι → Box) (p : ℕ) (D : ℝ) (v w : ι → ℝ) :=
  ∀ t, 1/2 < t →
    Tendsto (fun i => wedge (fun s => adjusted (G i) s (v i) (w i)) p (t*(2*D)))
      (U:Filter ι) (𝓝 0)

lemma move_start {B₀ : ι → ℝ → ℝ → ℝ} (a : Lines U L B₀)
    (e : 1/4 < A) (c : D < L) (i : ∀ j, v j ∈ Set.Icc A D)
    (d : ∀ t, 1/2 < t → Tendsto (fun j => cross B₀ p t j (v j)) (U:Filter ι) (𝓝 0))
    (k : 1/2 < t) (o : x ∈ arc L) :
    Tendsto (fun j => cross B₀ p t j x) (U:Filter ι) (𝓝 0) := by
  have h : Set.Icc A D ∈ U.map v := by
    change ∀ᶠ j in (U:Filter ι), v j ∈ Set.Icc A D
    exact Eventually.of_forall i
  obtain ⟨b,j,g⟩ := isCompact_Icc.ultrafilter_le_nhds' _ h
  have m : b ∈ arc L := ⟨e.trans_le j.1,j.2.trans_lt c⟩
  refine a.continue_at m ?_ k o tendsto_const_nhds
  obtain ⟨T,z⟩ := a.realize p
  intro s q
  have f := tendsto_nhds_unique ((z s q).moves m (v:=v) g) (d s q)
  exact f ▸ (z s q).at_point m

#print axioms dilation
#print axioms wedge_dilate
#print axioms move_start

end YMCS.Five.Exterior.OneSquare.Rectangle
