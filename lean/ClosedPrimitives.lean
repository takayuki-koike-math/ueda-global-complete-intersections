import PrimitiveVanishing
import ANNS.ChapterIII.ClosedPluriharmonicForm

/-!
# Local normalized primitives in Lemma 4.3

Integrate on convex ambient charts using the Poincaré theorem as in
ANNS III.2.77. The pullback condition normalizes the constants on the
hypersurface. The chain rule then identifies the germs across charts.
-/

namespace KT3.Primitive
open Filter Set Metric
open scoped Topology

variable {J E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

noncomputable section

/-- Closedness of a holomorphic one-form in coordinates. -/
def ClosedAt (ω : E → E →L[ℂ] ℂ) (x : E) : Prop :=
  DifferentiableAt ℂ ω x ∧ ∀ u v, fderiv ℂ ω x u v = fderiv ℂ ω x v u

/-- The projection is to the zero section along a fixed normal direction.
The integral is used only near points at which the chart is defined. -/
def transverseIntegral (n : E →L[ℂ] ℂ) (e : E) (ω : E → E →L[ℂ] ℂ) (x : E) :=
  ∫ᶜ z in Path.segment (x - (n x) • e) x, ω z

variable {ω : E → E →L[ℂ] ℂ} {p : E} {n : E →L[ℂ] ℂ} {e : E}

theorem transverseIntegral_zero (ω : E → E →L[ℂ] ℂ) (e : E) (hp : n p = 0) :
    transverseIntegral n e ω p = 0 := by
  simp [transverseIntegral, hp, curveIntegral_segment]

/-- The segment in the zero section contributes nothing to the integral. -/
private theorem horizontal_integral {q : E} {r : ℝ} (hp : n p = 0) (hq : n q = 0)
    (hr : 0 < r) (hqr : q ∈ ball p r)
    (ht : ∀ z ∈ ball p r, n z = 0 → ∀ u, n u = 0 → ω z u = 0) :
    (∫ᶜ z in Path.segment p q, ω z) = 0 := by
  rw [curveIntegral_segment]
  have h : EqOn (fun t : ℝ => ω (AffineMap.lineMap p q t) (q - p)) (fun _ => 0) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t h
    have hz : n (AffineMap.lineMap p q t) = 0 := by
      simp [AffineMap.lineMap_apply, hp, hq]
    exact ht _ ((convex_ball p r).lineMap_mem (mem_ball_self hr) hqr h)
      hz _ (by rw [map_sub, hp, hq, sub_zero])
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero]

/-- The locally defined transverse integral is a single representative
on the whole chart. Balls used to prove this may depend on the point.
No convexity of the hypersurface chart itself is needed. -/
theorem transverseIntegral_derivative (hp : n p = 0) (he : n e = 1)
    (hc : ∀ᶠ x in 𝓝 p, ClosedAt ω x)
    (ht : ∀ᶠ z in 𝓝 p, n z = 0 → ∀ u, n u = 0 → ω z u = 0) :
    ∀ᶠ x in 𝓝 p, HasFDerivAt (transverseIntegral n e ω) (ω x) x := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (hc.and ht)
  have hd (x : E) (hx : x ∈ ball p r) :
      HasFDerivWithinAt ω ((fderiv ℂ ω x).restrictScalars ℝ) (ball p r) x :=
    (((hb hx).1.1.hasFDerivAt).restrictScalars ℝ).hasFDerivWithinAt
  have symm (x : E) (hx : x ∈ ball p r) (u : E) (_ : u ∈ tangentConeAt ℝ (ball p r) x)
      (v : E) (_ : v ∈ tangentConeAt ℝ (ball p r) x) :
      ((fderiv ℂ ω x).restrictScalars ℝ) u v = ((fderiv ℂ ω x).restrictScalars ℝ) v u :=
    (hb hx).1.2 u v
  let g (x : E) := ∫ᶜ z in Path.segment p x, ω z
  let proj (x : E) := x - n x • e
  have hproj : Tendsto proj (𝓝 p) (𝓝 p) := by
    have h : ContinuousAt proj p := continuousAt_id.sub (n.continuous.continuousAt.smul continuousAt_const)
    have h0 : proj p = p := by simp [proj, hp]
    simpa only [h0] using h.tendsto
  have hm := mem_ball_self (x := p) hr
  have heq : transverseIntegral n e ω =ᶠ[𝓝 p] g := by
    filter_upwards [ball_mem_nhds p hr, hproj.eventually (ball_mem_nhds p hr)] with x hx hy
    have h0 : n (proj x) = 0 := by simp [proj, he]
    have hv := (convex_ball p r).curveIntegral_segment_add_eq_of_hasFDerivWithinAt_symmetric
      hd symm hm hy hx
    rw [horizontal_integral hp h0 hr hy (fun _ hz => (hb hz).2), zero_add] at hv
    exact hv
  filter_upwards [ball_mem_nhds p hr, eventually_eventually_nhds.mpr heq] with x hx hu
  have h : HasFDerivWithinAt g (ω x) (ball p r) x :=
    (convex_ball p r).hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
      hd symm hm hx
  exact (h.hasFDerivAt (isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq hu

/-- Local uniqueness after fixing the value at one point. -/
theorem germ_eq_of_derivative {f g : E → ℂ} {p : E}
    (hp : f p = g p)
    (hd : ∀ᶠ x in 𝓝 p, ∃ u : E →L[ℂ] ℂ, HasFDerivAt f u x ∧ HasFDerivAt g u x) :
    f =ᶠ[𝓝 p] g := by
  obtain ⟨r, hr, hh⟩ := Metric.mem_nhds_iff.mp hd
  have hd0 (x : E) (hx : x ∈ ball p r) : HasFDerivAt (f - g) (0 : E →L[ℂ] ℂ) x := by
    obtain ⟨u, h1, h2⟩ := hh hx
    simpa only [sub_self] using h1.sub h2
  have hd' : DifferentiableOn ℂ (f - g) (ball p r) :=
    fun x hx => (hd0 x hx).differentiableAt.differentiableWithinAt
  have h0 (x : E) (hx : x ∈ ball p r) : fderivWithin ℂ (f - g) (ball p r) x = 0 := by
    rw [fderivWithin_of_isOpen isOpen_ball hx, (hd0 x hx).fderiv]
  filter_upwards [ball_mem_nhds p hr] with x hx
  have h := (convex_ball p r).is_const_of_fderivWithin_eq_zero hd' h0 hx (mem_ball_self hr)
  rw [Pi.sub_apply, Pi.sub_apply, hp, sub_self] at h
  exact sub_eq_zero.mp h

variable (C : Charts J E)

/-- Coordinate compatibility for a one-form, including the Jacobian of
the chart transition. This is tested only as a germ on each overlap. -/
def FormChanges (α : J → E → E →L[ℂ] ℂ) : Prop :=
  ∀ j k p, p ∈ C.overlap j k → ∀ᶠ x in 𝓝 p,
    DifferentiableAt ℂ (C.change j k) x ∧
    α j x = (α k (C.change j k x)).comp (fderiv ℂ (C.change j k) x)

theorem normalized_glues {α : J → E → E →L[ℂ] ℂ} {f : J → E → ℂ}
    (hc : FormChanges C α) (hz : VanishesOnY C f)
    (hd : ∀ j p, p ∈ C.Y j → ∀ᶠ x in 𝓝 p, HasFDerivAt (f j) (α j x) x) :
    Glues C f := by
  intro j k x hx
  have hj := C.left j k x hx
  have hk := C.right j k x hx
  apply germ_eq_of_derivative (g := f k ∘ C.change j k)
  · rw [Function.comp_apply, hz j x hj, hz k _ hk]
  filter_upwards [hd j x hj, (C.coord j k x hx).tendsto.eventually (hd k _ hk),
    hc j k x hx] with y h1 h2 h3
  exact ⟨_, h1, (h2.comp y h3.1.hasFDerivAt).congr_fderiv h3.2.symm⟩

/-- Charts adapted to the same linear normal coordinate. -/
def Adapted (n : E →L[ℂ] ℂ) : Prop :=
  ∀ j p, p ∈ C.Y j → n p = 0 ∧ ∀ᶠ x in 𝓝 p, n x = 0 → x ∈ C.Y j

/-- Holomorphic closedness near the hypersurface and the zero pullback
in adapted coordinates give a normalized primitive on each chart. -/
theorem primitive [FiniteDimensional ℂ E] (axis : Adapted C n) (he : n e = 1)
    (α : J → E → E →L[ℂ] ℂ)
    (hc : ∀ j p, p ∈ C.Y j → ∀ᶠ x in 𝓝 p, ClosedAt (α j) x)
    (hchange : FormChanges C α)
    (ht : ∀ j p, p ∈ C.Y j → ∀ u, n u = 0 → α j p u = 0) :
    ∃ f, Hol C f ∧ Glues C f ∧ VanishesOnY C f ∧
      ∀ j p, p ∈ C.Y j → α j =ᶠ[𝓝 p] fderiv ℂ (f j) := by
  let f (j : J) := transverseIntegral n e (α j)
  have hz : VanishesOnY C f :=
    fun j p hp => transverseIntegral_zero (α j) e (axis j p hp).1
  have hd (j : J) (p : E) (hp : p ∈ C.Y j) :
      ∀ᶠ x in 𝓝 p, HasFDerivAt (f j) (α j x) x := by
    apply transverseIntegral_derivative (axis j p hp).1 he (hc j p hp)
    filter_upwards [(axis j p hp).2] with x hx
    exact fun hn => ht j x (hx hn)
  refine ⟨f, ?_, normalized_glues C hchange hz hd, hz,
    fun j p hp => (hd j p hp).mono fun _ h => h.fderiv.symm⟩
  intro j p hp
  obtain ⟨r, hr, hh⟩ := Metric.mem_nhds_iff.mp (hd j p hp)
  have hg : DifferentiableOn ℂ (f j) (ball p r) :=
    fun _ hx => (hh hx).differentiableAt.differentiableWithinAt
  exact Oka.Cauchy.analyticOnNhd_of_differentiableOn isOpen_ball hg p (mem_ball_self hr)

end
end KT3.Primitive

#print axioms KT3.Primitive.transverseIntegral_zero
#print axioms KT3.Primitive.transverseIntegral_derivative
#print axioms KT3.Primitive.germ_eq_of_derivative
#print axioms KT3.Primitive.normalized_glues
#print axioms KT3.Primitive.primitive