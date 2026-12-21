import ANNS.ChapterI.NormalQuotient
import ANNS.ChapterIII.AdjunctionReal

/-! # Real and complex normal quotients in arbitrary dimensions

This extends the comparison of ANNS III.2.145 to maps of arbitrary
dimensions and gives a linear identification with the perpendicular
spaces in the normal tube construction of ANNS I.8.4. -/
namespace KT3.IntrinsicNormal.RealFiber
open CategoryTheory TopologicalSpace Function
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.ComplexTangent AnalyticGeometry.Adjunction
open ANNS.NormalTube ANNS.NormalGeometry
open scoped Topology Classical Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {m n : ℕ}
    (a : AX.Pure n) (b : A.Pure m) (F : Y → X) (y : Y)

abbrev image (y : Y) : Submodule ℝ (realTangent a (F y)) :=
  letI := a.charted
  letI := b.charted
  tangentImage (H m) (H n) F y

abbrev realQuot := realTangent a (F y) ⧸ image a b F y
abbrev complexQuot := (TA a).V (F y) ⧸ LinearMap.range (inclusionMap a b F y)

def space := complexQuot a b F y

instance : AddCommGroup (space a b F y) :=
  inferInstanceAs (AddCommGroup (complexQuot a b F y))

instance : Module ℂ (space a b F y) :=
  inferInstanceAs (Module ℂ (complexQuot a b F y))

instance : Module ℝ (space a b F y) := Module.compHom _ (algebraMap ℝ ℂ)

instance : IsScalarTower ℝ ℂ (space a b F y) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

def proj : realTangent a (F y) →ₗ[ℝ] space a b F y where
  toFun v := (LinearMap.range (inclusionMap a b F y)).mkQ (toComplex a _ v)
  map_add' u v := by rw [map_add,map_add]
  map_smul' t v := by rw [toComplex_smul,map_smul]; rfl

theorem onto : Surjective (proj a b F y) :=
  (Submodule.mkQ_surjective (LinearMap.range (inclusionMap a b F y))).comp
    (toComplex a (F y)).surjective

variable {F} (f : A.Regular AX F)

include f in
theorem kernel : image a b F y = LinearMap.ker (proj a b F y) := by
  ext v
  change v ∈ LinearMap.range (realDifferential a b F y) ↔
    (LinearMap.range (inclusionMap a b F y)).mkQ (toComplex a (F y) v) = 0
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,(toComplex_derivative a b F f y w).symm⟩
  rintro ⟨w,hw⟩
  obtain ⟨u,rfl⟩ := (toComplex b y).surjective w
  exact ⟨u,(toComplex a _).injective ((toComplex_derivative a b F f y u).trans hw)⟩

def iso (f : A.Regular AX F) : realQuot a b F y ≃ₗ[ℝ] space a b F y :=
  (Submodule.quotEquivOfEq _ _ (kernel a b y f)).trans
    ((proj a b F y).quotKerEquivOfSurjective (onto a b F y))

theorem iso_mk (v : realTangent a (F y)) :
    iso a b y f ((image a b F y).mkQ v) = proj a b F y v := rfl

variable (g : letI := a.charted; letI := a.real ∞; NativeMetric (H n) X)

def plane (f : A.Regular AX F) :
    letI := a.charted
    letI := b.charted
    letI := a.real ∞
    ↥(perpendicular g (H m) F y) ≃ₗ[ℝ] space a b F y := by
  let := a.charted
  let := b.charted
  let := a.real ∞
  exact (representative g (F := H m) (i := F) y).symm.trans (iso a b y f)

theorem plane_apply :
    letI := a.charted
    letI := b.charted
    letI := a.real ∞
    ∀ v : ↥(perpendicular g (H m) F y), plane a b y g f v = proj a b F y v.val := by
  let := a.charted
  let := b.charted
  let := a.real ∞
  intro v
  rfl

end
end KT3.IntrinsicNormal.RealFiber
#print axioms KT3.IntrinsicNormal.RealFiber.iso_mk
#print axioms KT3.IntrinsicNormal.RealFiber.plane
#print axioms KT3.IntrinsicNormal.RealFiber.plane_apply
