import LongThermal

/-!
# A small spread over the target time bounds the extension cost
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
open LimitRank (Fast pref Uniform)
variable {sp : Spectrum (Stress.rect Z₀)} {κ η δ ε γ M ρ σ : ℝ} {i : ℕ}

def Retained (W : ℕ → ℝ) (d : ℕ) (U η : ℝ) :=
  ∀ i < d, 0 < W i ∧ Stress.jump W i * U ≤ η

lemma Retained.floor (w : Retained W d U η) (h : HeatList f W) (p : 0 < U) :
    (d:ℝ)*(1-η) ≤ Stress.heatMass f W U := by
  have v := (Stress.relative_list h).sides d p
  rw [Stress.mass_log h,← v]
  refine le_trans ?_ (le_add_of_nonneg_right (rest_nn (Stress.relative_list h) d U))
  have e : (d:ℝ)*(1-η) = ∑ _i ∈ range d, (1-η) := by
    rw [sum_const,card_range,nsmul_eq_mul]
  rw [e]
  refine sum_le_sum fun i j => ?_
  obtain ⟨r,k⟩ := w i (mem_range.mp j)
  rw [Stress.unit_exp h r]
  linarith only [k,add_one_le_exp (-Stress.jump W i*U)]

lemma ratio_upper {x y w : ℝ} (p : 0 < d) (i : 0 < x) (j : 0 < y) (k : w ≤ y)
    (g : x ≤ d+7*η) (l : (d:ℝ)*(1-η) ≤ y) (b : η ≤ 1/2) (c : 0 ≤ η) :
    x*w/y^2-1 ≤ 16*η := by
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  have y₁ : (d:ℝ)/2 ≤ y := by
    linarith only [l,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) d)]
  have e : x ≤ (16*η+1)*y := by
    linarith only [g,l,mul_le_mul_of_nonneg_left y₁ c,
      mul_le_mul_of_nonneg_right (by exact_mod_cast p : (1:ℝ) ≤ d) c]
  rw [sq,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left k i.le).trans (mul_le_mul_of_nonneg_right e j.le)

theorem Retained.price (w : Retained W d (T+u) η)
    (h : HeatList (fun t => Stress.rect Z₀ t X Y) W)
    (x : 0 < X) (y : 0 < Y) (p : 0 < d) (t : 0 < T) (s : 0 ≤ u)
    (b : η ≤ 1/2) (c : 0 ≤ η)
    (g : Stress.heatMass (fun t => Stress.rect Z₀ t X Y) W T ≤ d+7*η) :
    LengthChange.factor Z₀ X Y T (T+u+u) ≤ 16*η := by
  have j : 0 < T+u := by positivity
  rw [BoxControl.ratio_identity _ _ _ _ _ (log (W 0)/(X*Y)),
    show (T+(T+u+u))/2=T+u by ring,mass_eq x y h,mass_eq x y h,mass_eq x y h]
  exact ratio_upper p (Stress.mass_pos h t) (Stress.mass_pos h j)
    (Stress.mass_decrease h j (le_add_of_nonneg_right s)) g (w.floor h j) b c

#print axioms Retained.floor
#print axioms ratio_upper
#print axioms Retained.price

end YMCS.Marked.InfiniteBox.Cylinder
