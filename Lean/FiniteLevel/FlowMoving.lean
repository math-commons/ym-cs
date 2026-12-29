import FlowMesh
/-!
# Scale factors in a compact interval track the intended physical periods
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

def dilation (j : ℕ) (β : ℝ) := 2*base j / β

lemma dilation_range (h : PeriodBand j β) : dilation j β ∈ Set.Icc (1:ℝ) 2 :=
  ⟨(one_le_div h.pos).mpr h.2,(div_le_iff₀ h.pos).mpr (by linarith only [h.1])⟩

lemma length_eq (n m : ℕ) (h : PeriodBand j β) (i : Axis) :
    lengths (meshAt n m h) i =
      dilation j β * lengths ((regularGrid m).mesh (j+1) (panel n 1)) i := by
  change 4/β * _ = dilation j β * ((regularGrid m).spacing (j+1) * _)
  have u := h.pos
  rw [grid_spacing,dilation,base,pow_succ]
  unfold meshAt FiveBox.Schedule.lattice
  field_simp
  norm_num

lemma exact_lengths (n m j : ℕ) :
    lengths ((regularGrid m).mesh j (panel n 1)) =
      ObservationGrid.cell (aspect n * scale (regularGrid m) n)
        (2 / aspect n * (aspect n * scale (regularGrid m) n))
        (2 / aspect n * (aspect n * scale (regularGrid m) n)) := by
  rw [CapSignal.across,CapSignal.times]
  have v : 0 < CapSignal.width n := by unfold CapSignal.width; omega
  have u := (regularGrid m).side_length j (show 0 < 1 by decide)
  rw [Nat.cast_one,one_mul] at u
  funext i
  fin_cases i
  · exact (regularGrid m).side_length j v
  · exact (regularGrid m).side_length j v
  · exact u

variable {I : Type} {f : Filter I} {J : I → ℕ} {b : I → ℝ}

theorem moving (n m : ℕ) (h : ∀ i, PeriodBand (J i) (b i)) (a : Tendsto J f atTop)
    (t : Tendsto (fun i => dilation (J i) (b i)) f (𝓝 x)) :
    Tendsto (fun i => meshAt n m (h i)) f
      (Thin.meshes 1 (x * scale (regularGrid m) n) (aspect n)) := by
  apply tendsto_comap_iff.mpr
  have u : Tendsto b f atTop := by
    refine tendsto_atTop_mono (fun i => (h i).1) ?_
    exact ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp a).const_mul_atTop
      (by norm_num : (0:ℝ) < 16)
  refine Tendsto.prodMk_nhds ((tendsto_const_nhds (x:=(4:ℝ))).div_atTop u) ?_
  apply tendsto_pi_nhds.mpr
  intro v
  simp only [length_eq,exact_lengths]
  convert t.mul_const _ using 2
  fin_cases v <;> simp [ObservationGrid.cell] <;> ring

#print axioms dilation_range
#print axioms length_eq
#print axioms exact_lengths
#print axioms moving

end YMCS.Marked.FiniteLevel.Flow
