import EntropyDouble

/-!
# A doubled-time alternative for every factor below two
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}
variable {I : Type} [Fintype I] {W : ℕ → ℂ} {c : I → ℝ} {s : I → ℕ}

open Five.Exterior.OneSquare Five.Exterior.OneSquare.Gibbs.Adjacent
open Five.Exterior.Slab.AlongTime.Pressure (size)
variable {R H : ℝ} {k₀ : ℕ} {o : Mesh 1}

open MeasureTheory

open Five.Exterior.LimitRank
variable {δ ε μ D K₀ A₀ : ℝ}
variable {W₁ : Period → ℝ}
open InfiniteBox.Cylinder (Unsplit UniformSeparation crossSection grow_two Flat)
variable {sp : Five.Exterior.Spectrum (rect P)}

open Five.Exterior.Slab
variable {S : ℝ}

lemma price_reading (P : Period → ℝ) (R t : ℝ) :
    effective (sectionLog (Torus.ObservationGrid.relative P 1) R) (t*R) = Thin.reading (Five.box P R) t := by
  have e : Thin.reading (Five.box (Torus.ObservationGrid.relative P 1) R) t = Thin.reading (Five.box P R) t := by
    rw [Torus.ObservationGrid.relative,shift_box,Thin.reading,Thin.reading,Thin.countAt,Thin.countAt,
      Five.Exterior.Slab.shifted,Five.Exterior.Slab.shifted]
    congr 1
    ring
  rw [← e]
  simp only [Thin.reading,Thin.countAt,sectionLog,rect,Five.box,effective,mul_assoc (2:ℝ) t R]

theorem two_exact (k₀ : ℕ) (i : 0 < S) (d : PairCap v H) :
    Thin.Two 1 k₀ S (1/v) H ↔ ThermalBound.Scalar k₀ 1 := by
  constructor
  · rintro ⟨R,p,h⟩
    obtain ⟨_,_,q⟩ := double_rate i p d h
    exact q.2.1
  intro s
  obtain ⟨P,a,_⟩ := Descent.common_profile (k₀:ℤ) one_pos
  obtain ⟨b,w⟩ := Stress.relative_data a
  have t := one_div_pos.mpr d.admissible.pos
  obtain ⟨u,x,e,_⟩ := d
  obtain ⟨R,p,h,_⟩ := ((eventually_gt_atTop 0).and (late_cap b w s e u)).exists
  have j := mul_pos t p
  have y : 0 < 2*R := by positivity
  have l := (entropy_bounds (section_convex b p) j
    (force_at b.trace j y y).differentiableAt).1.trans_lt h
  have m := (log_lt_log_iff (exp_pos _) (one_pos.trans u)).mp l
  change effective (sectionLog (Torus.ObservationGrid.relative P 1) R) (1/v*R) < H at m
  rw [price_reading] at m
  haveI := Thin.live i p t
  exact ⟨R,p,((Thin.raw_limit a one_pos i p t).eventually (gt_mem_nhds m)).frequently.mono
    (fun _ z => z.le)⟩

theorem two_below (k₀ : ℕ) (i : 0 < S) (p : 1 < H) (q : H < 2) (r : timeRatio H ≤ v) :
    Thin.Two 1 k₀ S (1/v) H ↔ ThermalBound.Scalar k₀ 1 :=
  two_exact k₀ i (direct_aspect p q r)

theorem double_table :
    PairCap 1 (1521/1373) ∧ PairCap 2 (128/89) ∧ PairCap 3 (121/73) ∧
    PairCap 4 (800/449) ∧ PairCap 8 (242/125) ∧ PairCap 16 (121/61) := by
  obtain ⟨a,b,c,d,e,f⟩ := cooling_table
  exact ⟨⟨by norm_num,_,a,by norm_num⟩,⟨by norm_num,_,b,by norm_num⟩,
    ⟨by norm_num,_,c,by norm_num⟩,⟨by norm_num,_,d,by norm_num⟩,
    ⟨by norm_num,_,e,by norm_num⟩,⟨by norm_num,_,f,by norm_num⟩⟩

#print axioms price_reading
#print axioms two_exact
#print axioms two_below
#print axioms double_table

end YMCS.Marked.Stress.Time
