import HodgeGauge
import ANNS.ChapterII.LocalDRCycle
import KahlerPull

/-! # Degree one of the normalized scalar Čech–Dolbeault comparison
Local primitives give the canonical negative sign via ANNS A.1.5. -/
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.BaseMap
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation Dolbeault
open ANNS.ChapterIII.UedaEstimate.Cech
open LocalDeRham
open scoped ContDiff
open AnalyticGeometry.Picard (reals)
open AnalyticGeometry.Picard.Torus (dol realEquiv realEquiv_apply)
attribute [local instance] OrderedCech.has_ext ANNS.ChapterII.sections_additive
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7500
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 240000

namespace KT3.HodgeGauge
open KT3.DolbeaultPull
noncomputable section

variable {Y : TopCat.{0}} [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
    {A : Atlas Y} {n : ℕ} (b : A.Pure n)
    {J : Type} {O : J → Opens Y} (hu : iSup O = ⊤)
    (t : Edges O ℝ) (ht : ANNS.ChapterIII.UedaEstimate.Cech.Closed t)

def encodedTurns : CechSign.C (coeff (line A) b 0) O 1 :=
  cm O (reals A.object ≫ (scalarIso b).inv) 1 t

include ht in
omit [SecondCountableTopology Y] in
theorem encoded_closed : d (additiveSheaf (line A) b 0) O 1 (encodedTurns b t) = 0 := by
  erw [encodedTurns,d_cm,ht,map_zero]

variable {b} (g : Fundamental.Metric b) (hg : g.Kahler)

theorem scalar_turns :
    Underlying.via (coeff (line A) b 0) (scalarIso b) 1
      (CechSign.via hu (coeff (line A) b 0) 1 (cl _ (encoded_closed b t ht))) =
      realEquiv g hg (classOf hu t ht) := by
  rw [Underlying.via_apply,realEquiv_apply]
  let φ := reals A.object ≫ (scalarIso b).inv
  let N := coeff (line A) b 0
  change Sheaf.H.map _ 1 (Underlying.compare N 1 ((Underlying.compare N 1).symm
    (kappa _ 1 hu (cl (cm O φ 1 t) _)))) = _
  erw [AddEquiv.apply_symm_apply,← cl_cm φ t ht,kappa_natural,BaseMap.map_compose]
  unfold φ
  erw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

variable (b) (z : ANNS.NonnegativeCohomology.cycles ((line A).dbar ⊤ 0) 1)

/-- Two equations on local primitives, before passing to cohomology. -/
def Descends : Prop :=
  letI := b.charted
  letI := b.real ∞
  let D := diagramA (line A) b 0
  ∃ h : CechSign.C (D.K.X 0) O 0,
    d (CechSign.ab (D.K.X 0)) O 0 h = CechSign.push O D.ι 1 (encodedTurns b t) ∧
    CechSign.push O (D.K.d 0 1) 0 h = CechSign.aug (D.K.X 1) O z.val

variable {b}
theorem scalar_degree_one (h : Descends b t z) :
    realEquiv g hg (classOf hu t ht) =
      -dol b (ANNS.NonnegativeCohomology.classOf _ (fun _ x => (line A).dbar_square x) 1 z) := by
  let _ := b.charted
  let _ := b.real ∞
  let D := diagramA (line A) b 0
  let f : ANNS.NonnegativeCohomology.cycles D.δ 1 := z
  obtain ⟨a,ha⟩ := D.exists_cycle _ f
  obtain ⟨p,hp,hd⟩ := h
  have hs : CechSign.Steps D.K O 0 0 (CechSign.push O D.ι 1 (encodedTurns b t)) 0 a := by
    refine .last p hp ?_
    change _ = CechSign.aug (D.K.X 1) O (D.globalValue 1 a)
    rw [ha]
    exact hd
  have hk := D.ordinary_steps (resolutionA (line A) b 0) hu _ (encoded_closed b t ht) a f ha hs
  rw [show ResolutionSign.sign (0+1) = -1 by decide,neg_one_smul] at hk
  rw [← scalar_turns hu t ht g hg,← scalar_one,← map_neg]
  let M := ordinaryA (line A) b 0 1
  let x := CechSign.via hu (coeff (line A) b 0) 1 (cl _ (encoded_closed b t ht))
  exact congrArg (Underlying.via (coeff (line A) b 0) (scalarIso b) 1)
    ((M.symm_apply_apply x).symm.trans (congrArg M.symm hk))

theorem factor_degree_one (η : KahlerOne.Space g)
    (hz : Descends b t (factor⁻¹ • KahlerOne.antiCycle g hg (KahlerOne.holomorphic g η))) :
    factor • realEquiv g hg (classOf hu t ht) = -KahlerOne.hodge g hg η := by
  rw [scalar_degree_one hu t ht g hg _ hz,map_smul,map_smul,smul_neg,
    smul_inv_smul₀ factor_ne]
  rfl

end
end KT3.HodgeGauge
#print axioms KT3.HodgeGauge.factor_degree_one
#print axioms KT3.HodgeGauge.scalar_degree_one
#print axioms KT3.HodgeGauge.scalar_turns
