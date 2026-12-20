module

public import AdjunctionVolume
public import ANNS.ChapterIII.GoodAlternating
public import ANNS.ChapterIII.CanonicalTransition

/-! # Holomorphic volume comparison along an immersion of codimension one -/

@[expose] public section
noncomputable section
open Set Filter Function Matrix
open scoped Topology Classical Matrix
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.Volume
open ANNS.ChapterIII.ComplexTangent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 490000
set_option maxRecDepth 5200
open TopologicalSpace Atlas

variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {n : ℕ} (a : A.Pure (n+1)) (b : B.Pure n) {F : Y → X}
    {p p' y : Y} {q q' : X} {g g' u : X → ℂ} {w v : H (n+1)}

def density (F : Y → X) (p : Y) (q : X) (g : X → ℂ) (w : H (n+1)) (y : Y) : ℂ :=
  ratio (grad a q g (F y)) (mapD a b F p q y) w

theorem annihilate (f : B.Regular A F) (hp : y ∈ (b.coord p).source)
    (hq : F y ∈ (a.coord q).source) (hg : A.Good g (F y)) (he : g ∘ F =ᶠ[𝓝 y] 0)
    (z : H n) : grad a q g (F y) (mapD a b F p q y z) = 0 := by
  have h := composition a b F f hp hq hg
  rw [grad_zero b he hp] at h
  exact DFunLike.congr_fun h.symm z

theorem density_ne (f : B.Immersion A F) (hp : y ∈ (b.coord p).source)
    (hq : F y ∈ (a.coord q).source) (hg : A.Good g (F y)) (he : g ∘ F =ᶠ[𝓝 y] 0)
    (hw : grad a q g (F y) w ≠ 0) : density a b F p q g w y ≠ 0 :=
  ratio_ne (annihilate a b f.regular hp hq hg he) hw (mapD_injective a b F f hp hq)

theorem density_good (f : B.Regular A F) (hp : y ∈ (b.coord p).source)
    (hq : F y ∈ (a.coord q).source) (hg : A.Good g (F y))
    (hw : grad a q g (F y) w ≠ 0) : B.Good (density a b F p q g w) y := by
  have ht := mapD_good a b F f hp hq
  have hu : B.Good (fun z => grad a q g (F z) w) y :=
    ((grad_good a hg hq).comp (f y)).clm_apply (good_const w)
  have hv : B.Good (fun z => (columns w (mapD a b F p q z)).det) y := by
    apply good_det
    intro i j
    cases j using Fin.cases with
    | zero => exact good_const (w i)
    | succ k => exact good_pi.mp (ht.clm_apply (good_const (Pi.single k 1))) i
  apply AnalyticAt.div hv hu
  change grad a q g (F ((B.chart y).e.symm ((B.chart y).e y))) w ≠ 0
  rwa [(B.chart y).e.left_inv (B.mem y)]

theorem density_change (f : B.Immersion A F) (hp : y ∈ (b.coord p).source)
    (hq : F y ∈ (a.coord q).source) (hp' : y ∈ (b.coord p').source)
    (hq' : F y ∈ (a.coord q').source)
    (hg : A.Good g (F y)) (hg' : A.Good g' (F y)) (hu : A.Good u (F y))
    (he : g ∘ F =ᶠ[𝓝 y] 0) (he' : g' ∘ F =ᶠ[𝓝 y] 0)
    (hm : g' =ᶠ[𝓝 (F y)] u * g)
    (hw : grad a q g (F y) w ≠ 0) (hv : grad a q' g' (F y) v ≠ 0) :
    (Jacobian.hol ((a.coord q).symm.trans (a.coord q')) (a.coord q (F y))).det *
      density a b F p q g w y =
    u (F y) * (density a b F p' q' g' v y *
      (Jacobian.hol ((b.coord p).symm.trans (b.coord p')) (b.coord p y)).det) := by
  apply change _ _ _ _ _ (annihilate a b f.regular hp' hq' hg' he')
    (mapD_injective a b F f hp' hq') hw hv
  · intro z
    rw [a.velocity_matrix,b.velocity_matrix]
    exact mapD_change a b F f.regular hp hq hp' hq' z
  · rw [a.velocity_matrix,← grad_change a hg' hq hq',
      grad_product a hg hu he.eq_of_nhds hm hq]
    rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.Volume
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.Volume.density_ne
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.Volume.density_good
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.Volume.density_change
