import CutLengthMesh
/-!
# Fixed-shape continuum limits along the shorter physical time scales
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
open Mirror.Perturb
namespace Halving
variable {B t : ℝ} {z : ℂ} {d : ℕ}

lemma side_eq (n m : ℕ) (h : Above j β) (i : Axis) :
    lengths (finer n m h) i =
      dilation j β * lengths ((regularGrid m).mesh (j+1) (panel n 1)) i := by
  change 4/β * _ = dilation j β * ((regularGrid m).spacing (j+1) * _)
  have u := h.pos
  rw [grid_spacing,dilation,base,pow_succ]
  unfold finer FiveBox.Schedule.lattice
  field_simp
  norm_num

variable {I : Type} {f : Filter I} {J : I → ℕ} {b : I → ℝ}

theorem trajectory (n m : ℕ) (h : ∀ i, Above (J i) (b i)) (a : Tendsto J f atTop)
    (t : Tendsto (fun i => dilation (J i) (b i)) f (𝓝 x)) :
    Tendsto (fun i => finer n m (h i)) f
      (Thin.meshes 1 (x * scale (regularGrid m) n) (aspect n)) := by
  apply tendsto_comap_iff.mpr
  have u : Tendsto b f atTop := by
    refine tendsto_atTop_mono (fun i => (h i).lower) ?_
    exact ((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp a).const_mul_atTop
      (by norm_num : (0:ℝ) < 16)
  refine Tendsto.prodMk_nhds ((tendsto_const_nhds (x:=(4:ℝ))).div_atTop u) ?_
  apply tendsto_pi_nhds.mpr
  intro v
  simp only [side_eq,exact_lengths]
  convert t.mul_const _ using 2
  fin_cases v <;> simp [ObservationGrid.cell] <;> ring

variable {X : I → ℝ}

theorem along (p : Candidate 1 l P) (n m : ℕ) (a : Tendsto J f atTop)
    (w : ∀ i, 1 ≤ X i) (u : Tendsto X f (𝓝 x)) (h : 1 ≤ x) :
    Tendsto (fun i => logRatio l n m (J i) (X i)) f (𝓝 (shapeValue P n m x)) := by
  have v := zero_lt_one.trans_le h
  have t : Tendsto (fun i => dilation (J i) (base (J i)*X i)) f (𝓝 (2 / x)) := by
    refine (tendsto_const_nhds.div u v.ne').congr fun i => ?_
    unfold dilation
    have z := base_pos (J i)
    field_simp
    rfl
  have q := (Thin.raw_limit p one_pos one_pos (mul_pos (div_pos two_pos v)
    (scale_pos (regularGrid m) n)) (aspect_pos n)).comp
      (trajectory n m (J:=J) (b:=fun i => base (J i)*X i) (fun i => show Above (J i) _ from ⟨le_mul_of_one_le_right (base_pos _).le (w i)⟩) a t)
  refine (q.log (exp_pos _).ne').congr fun i => ?_
  rw [Function.comp_apply,reading,Real.log_exp]
  rfl

#print axioms side_eq
#print axioms trajectory
#print axioms along

end Halving

end YMCS.Marked.FiniteLevel.Flow
