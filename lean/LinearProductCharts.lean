import CITransport
import SliceEquation
import IdealProduct

/-! # Reading a normalized hypersurface cover as product charts of rank one -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {n : ℕ} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y}

open Descent Descent.Frame KT3.IdealSequence KT3.SerreRestriction.StepTwo
variable {M : Modules.Mod AX.object.space.toRingedSpace}
    {s : Fin 1 → Frame.sec M ⊤} {N : Edges U Torus} {bx : AX.Pure (n+1)}

theorem matched_ratio (P : ProductCover i U n) (hn : P.Normalized N)
    {e : ∀ j, Frame M (P.W j)} (he : ∀ j, LocalEqn i s (e j) (P.frame j))
    (hj : p ∈ U j) (hk : p ∈ U k) :
    ratio (e j) (e k) (i.val.base p) = transition N j k p := by
  let z : ↥(P.W j ⊓ P.W k) := ⟨_,(P.trace j p).mpr hj,(P.trace k p).mpr hk⟩
  have ht : transition N j k p ≠ 0 := norm_ne_zero_iff.mp ((point_norm _).trans_ne one_ne_zero)
  apply mul_right_cancel₀ (inv_ne_zero ht)
  rw [mul_inv_cancel₀ ht,← hn j k p hj hk]
  change ratio (e j) (e k) z.val * ratio (P.frame j) (P.frame k) z.val = 1
  rw [ratio_val (e j) (e k) z,ratio_val (P.frame j) (P.frame k) z,
    (he j).opposite (he k),← map_mul,coeff_inv,map_one]

def productPatch (P : ProductCover i U n) (j : J) :
    Patch A AX (show Y → X from i.val.base) (U j) n 1 where
  c := P.c j
  d := P.d j
  split := Slice.blocks n 1
  ambient := P.ambient j
  axis := P.axis j
  trace := by
    intro y hy
    refine ⟨P.inside hy,P.sub j hy,Prod.ext (P.first j y hy) ?_⟩
    funext a
    rw [Subsingleton.elim a 0]
    exact P.on_axis hy

theorem product_indices (g : J → Y) (hd : Function.Injective g)
    (hm : ∀ j, g j ∈ U j) (cov : iSup U = ⊤) :
    ∃ a : Y → J, (∀ p, p ∈ U (a p)) ∧ ∀ j, a (g j) = j := by
  have h (p : Y) : ∃ j, p ∈ U j ∧ ∀ k, g k = p → j = k := by
    by_cases he : ∃ j, g j = p
    · obtain ⟨j,rfl⟩ := he
      exact ⟨j,hm j,fun _ hk => hd hk.symm⟩
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show p ∈ iSup U by rw [cov]; trivial)
    exact ⟨j,hj,fun k hk => (he ⟨k,hk⟩).elim⟩
  choose a ha using h
  exact ⟨a,fun p => (ha p).1,fun j => (ha (g j)).2 j rfl⟩

theorem rankOne_derivative {x : X} {f w : X → H 1}
    {c : OpenPartialHomeomorph X (H (n+1))}
    (hc : AX.Admits ⟨n+1,c⟩) (hx : x ∈ c.source)
    (hf : AX.Good f x) (hw : AX.Good w x)
    (h : fderiv ℂ (f ∘ c.symm) (c x) = fderiv ℂ (w ∘ c.symm) (c x)) :
    AX.Good (fun y => f y 0) x ∧
    fderiv ℂ ((fun y => f y 0) ∘ c.symm) (c x) =
      fderiv ℂ ((fun y => w y 0) ∘ c.symm) (c x) := by
  let L := (ContinuousLinearMap.proj 0 : H 1 →L[ℂ] ℂ)
  have hd := ((Atlas.good_iff hc hx).mp hf).differentiableAt.hasFDerivAt
  have hw' := ((Atlas.good_iff hc hx).mp hw).differentiableAt.hasFDerivAt
  rw [h] at hd
  exact ⟨(analyticAt_pi_iff (f := fun l z => f ((AX.chart x).e.symm z) l)).mp hf 0,
    (L.hasFDerivAt.comp (c x) hd).fderiv.trans (L.hasFDerivAt.comp (c x) hw').fderiv.symm⟩

end
end KT3.CI
#print axioms KT3.CI.matched_ratio
#print axioms KT3.CI.productPatch
#print axioms KT3.CI.product_indices
#print axioms KT3.CI.rankOne_derivative
