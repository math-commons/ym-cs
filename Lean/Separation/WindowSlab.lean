import WindowTranslate
/-! Verify half-space support by two inequalities on link origins. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked

variable {N : Shape} {β : ℝ} {l r n : ℕ} {R h : ℤ} {ι : Type}
    {K : ℤ → ι → ι → ℂ}

open Mixed

def Slab (a b : ℤ) (F : Field N → ℂ) : Prop :=
  ∀ U V : Field N, (∀ e : Site N × Axis, a ≤ ((e.1 2).val:ℤ) →
    ((e.1 2).val:ℤ) ≤ b → U e = V e) → F U = F V

lemma Slab.early {a b : ℤ} {F : Field N → ℂ} (s : Slab a b F)
    (e : XJ.Cut N r) (hF : Continuous F) (v : R ≤ a) (w : b+R < r)
    (x : ℤ) (m : |x| ≤ R) : XJ.Early e (moveField x F) := by
  refine ⟨translate_cont _ hF,fun U => s _ _ ?_⟩
  rintro ⟨y,i⟩ j k
  change a ≤ ((y 2).val:ℤ) at j
  change ((y 2).val:ℤ) ≤ b at k
  let z := y+Plane.join 0 (x:Stamp N)
  have d : (N 2).val = r+1+r+1 := e
  rw [abs_le] at m
  have p : (z 2).val < r := by
    change (y 2+(x:Stamp N)).val < r
    have q : (y 2+(x:Stamp N)) = (((y 2).val:ℤ)+x : ℤ) := by
      rw [Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val]
    rw [q]
    have f := ZMod.val_intCast (n:=(N 2).val) (((y 2).val:ℤ)+x)
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at f
    omega
  exact LinkRP.fill_slice e U z i p

theorem slab_motion [Fintype ι] (a : EvenBox N) (b : 1 ≤ β)
    (u : XJ.Cut N r) {F : ι → Field N → ℂ} (v : ∀ i, Continuous (F i))
    (w : ∀ i, Slab R (r-R-1) (F i)) {B : ℝ}
    (cost : ∀ t : ℤ, |t| ≤ R → ∀ i, (panel β l F t i i).re ≤ B)
    (d : 1 ≤ n) (t : (n:ℤ) * |h| ≤ R) (i j : ι) :
    (n:ℝ) * ‖panel β l F h i j - panel β l F 0 i j‖ ≤ 2*B := by
  obtain ⟨_,e⟩ := a 2
  have c := supported (β:=β) (l:=l) e v fun i =>
    (w i).early u (v i) le_rfl (by omega)
  exact Hankel.motion (c.hankel a b) cost d t i j

#print axioms Slab.early
#print axioms slab_motion

end YMCS.Torus.WilsonLoop.Time.Separation

