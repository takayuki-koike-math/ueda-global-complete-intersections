import ComplexCovector
import CotangentEncoding

/-! # Cotangent coordinates in every admitted chart -/
namespace KT3.Covectors
open CategoryTheory TopologicalSpace Filter Topology
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation Bidegree
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X : TopCat.{0}} {A : Atlas X} {n : ℕ} (b : A.Pure n)

open KT3.KahlerOne
variable (c : OpenPartialHomeomorph X (H n)) (hc : A.Admits ⟨n,c⟩)

def display : (Forms A).Display :=
  ⟨⟨_,c⟩,hc,⊤,(Forms A).localFrame (),⟨c.source,c.open_source⟩,fun _ h => h,le_top⟩

def raw (x : X) : (Tangent.cotangent b).V x →ₗ[ℂ] (H n →L[ℂ] ℂ) :=
  read.comp ((LinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => Alg n) 0).comp
    (((enc b).read (display c hc) x).comp (fiber b x).symm.toLinearMap))

theorem injective {x : X} (hx : x ∈ c.source) : Function.Injective (raw b c hc x) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro v hv
  let t := (fiber b x).symm v
  have hz := read_zero ((enc b).degree (display c hc) x hx t 0) hv
  obtain ⟨a,ha,_,h⟩ := (enc b).cover ⊤ x trivial
  apply (fiber b x).symm.injective
  rw [map_zero]
  apply (enc b).injective a h x ha
  rw [map_zero]
  funext l
  rw [(enc b).transform a (display c hc) x ha hx t l,Fin.sum_univ_one,hz,map_zero,smul_zero]
  rfl

theorem bijective {x : X} (hx : x ∈ c.source) : Function.Bijective (raw b c hc x) := by
  let P := (Tangent.cotangent b).data
  obtain ⟨i,hi⟩ := P.cover x
  let : FiniteDimensional ℂ ((Tangent.cotangent b).V x) :=
    (P.frameEquiv i x hi).symm.finiteDimensional
  have h := injective b c hc hx
  refine ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h⟩
  rw [P.rank,← (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := H n) (F' := ℂ)).finrank_eq,
    Subspace.dual_finrank_eq,Module.finrank_pi,Fintype.card_fin]

/-- The off-chart value is only used to totalize the family. -/
def reader (x : X) : (Tangent.cotangent b).V x ≃ₗ[ℂ] (H n →L[ℂ] ℂ) :=
  if h : x ∈ c.source then LinearEquiv.ofBijective _ (bijective b c hc h)
  else LinearEquiv.ofBijective _ (bijective b (b.coord x) (b.admitted x) (b.mem x))

theorem on_chart {x : X} (hx : x ∈ c.source) (v : (Tangent.cotangent b).V x) :
    reader b c hc x v = read ((enc b).read (display c hc) x ((fiber b x).symm v) 0) := by
  rw [reader,dite_eq_left hx]
  rfl

theorem value (u : HolOne b) {x : X} (hx : x ∈ c.source) :
    reader b c hc x (u.val ⟨x,trivial⟩) =
      read (Presentation.Form.point (cycle b u).val (display c hc) x 0) := by
  rw [on_chart b c hc hx,cycle_point b u _ hx]

theorem change_chart (d : OpenPartialHomeomorph X (H n)) (hd : A.Admits ⟨n,d⟩)
    {x : X} (hx : x ∈ c.source) (hy : x ∈ d.source) (v : (Tangent.cotangent b).V x) :
    reader b c hc x v = (reader b d hd x v).comp (fderiv ℂ (d ∘ c.symm) (c x)) := by
  rw [on_chart b c hc hx,on_chart b d hd hy]
  apply read_pull ((enc b).degree (display d hd) x hy _ 0) ((enc b).degree (display c hc) x hx _ 0)
  rw [(enc b).transform (display c hc) (display d hd) x hx hy _ _,Fin.sum_univ_one]
  have he : (display c hc).coefficient (display d hd) 0 0 x = 1 := by
    let F := (Forms A).localFrame ()
    have h : x ∈ (Forms A).U () := trivial
    change F.read x (F.write x (Pi.single 0 1)) 0 = 1
    rw [F.read_write h,Pi.single_eq_same]
  rw [he,one_smul]
  rfl

end
end KT3.Covectors
#print axioms KT3.Covectors.injective
#print axioms KT3.Covectors.bijective
#print axioms KT3.Covectors.value
#print axioms KT3.Covectors.change_chart
