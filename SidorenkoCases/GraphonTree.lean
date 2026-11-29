module

public import SidorenkoCases.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Sidorenko's inequality for trees in graphons

We first apply the step-graphon `L¹` approximation bridge reducing any graphon
Sidorenko inequality to symmetric `[0, 1]`-valued finite matrices. We then prove
the weighted finite matrix inequality for every finite tree `H` by constructing
a degree-biased Markov random assignment along leaf attachments: the edge weights
cancel pointwise inside the relative entropy, and Gibbs' inequality yields the
weighted homomorphism density bound.
-/

open Finset SimpleGraph MeasureTheory LimitObjects Matrix

namespace TreeGraphon

/- ### Part 1: Step-graphon L¹ approximation bridge -/

def evalEdgeM {V : Type*} {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hMsym : ∀ i j, M i j = M j i) (φ : V → Fin N) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => M (φ u) (φ v), fun u v => hMsym (φ u) (φ v)⟩ e

private lemma measurable_val (W : LimitObjects.Graphon) :
    Measurable (fun p : UnitInterval × UnitInterval => (W p : ℝ)) :=
  measurable_subtype_coe.comp W.measurable

private lemma integrable_W (W : LimitObjects.Graphon) :
    Integrable (fun p : UnitInterval × UnitInterval => (W p : ℝ)) (volume.prod volume) :=
  Integrable.of_bound (measurable_val W).aestronglyMeasurable 1 <| Filter.Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (W p).2.1]
    exact (W p).2.2

private lemma measurable_evalEdge {V : Type*} [Fintype V] (W : LimitObjects.Graphon) (e : Sym2 V) :
    Measurable (fun x : V → UnitInterval => W.evalEdge x e) := by
  induction e using Sym2.ind with
  | _ u v =>
    exact (measurable_val W).comp ((measurable_pi_apply u).prodMk (measurable_pi_apply v))

private lemma evalEdge_nonneg {V : Type*} (W : LimitObjects.Graphon)
    (x : V → UnitInterval) (e : Sym2 V) : 0 ≤ W.evalEdge x e := by
  induction e using Sym2.ind with
  | _ u v => exact (W (x u, x v)).2.1

private lemma evalEdge_le_one {V : Type*} (W : LimitObjects.Graphon)
    (x : V → UnitInterval) (e : Sym2 V) : W.evalEdge x e ≤ 1 := by
  induction e using Sym2.ind with
  | _ u v => exact (W (x u, x v)).2.2

private lemma integrable_homIntegrand {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W : LimitObjects.Graphon) :
    Integrable (graphonHomIntegrand H W) (Measure.pi fun _ : V => (volume : Measure UnitInterval)) := by
  have hm : Measurable (graphonHomIntegrand H W) :=
    Finset.measurable_prod H.edgeFinset fun e _ => measurable_evalEdge W e
  refine Integrable.of_bound hm.aestronglyMeasurable 1 <| Filter.Eventually.of_forall fun x => ?_
  have h0 : 0 ≤ graphonHomIntegrand H W x :=
    Finset.prod_nonneg fun e _ => evalEdge_nonneg W x e
  have h1 : graphonHomIntegrand H W x ≤ 1 :=
    SidorenkoConjecture.prod_le_one_real (fun e _ => evalEdge_nonneg W x e) (fun e _ => evalEdge_le_one W x e)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

private lemma abs_prod_sub_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℝ) (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hb1 : ∀ i ∈ s, b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [prod_insert hx, prod_insert hx, sum_insert hx]
    set P := ∏ i ∈ s, a i
    set Q := ∏ i ∈ s, b i
    have hP0 : 0 ≤ P := Finset.prod_nonneg fun i hi => ha0 i (mem_insert_of_mem hi)
    have hP1 : P ≤ 1 := SidorenkoConjecture.prod_le_one_real
      (fun i hi => ha0 i (mem_insert_of_mem hi)) (fun i hi => ha1 i (mem_insert_of_mem hi))
    have hbx0 : 0 ≤ b x := hb0 x (mem_insert_self x s)
    have hbx1 : b x ≤ 1 := hb1 x (mem_insert_self x s)
    have hih := ih
      (fun i hi => ha0 i (mem_insert_of_mem hi)) (fun i hi => ha1 i (mem_insert_of_mem hi))
      (fun i hi => hb0 i (mem_insert_of_mem hi)) (fun i hi => hb1 i (mem_insert_of_mem hi))
    calc |a x * P - b x * Q|
        = |(a x - b x) * P + b x * (P - Q)| := by ring_nf
      _ ≤ |(a x - b x) * P| + |b x * (P - Q)| := abs_add_le _ _
      _ = |a x - b x| * |P| + |b x| * |P - Q| := by rw [abs_mul, abs_mul]
      _ = |a x - b x| * P + b x * |P - Q| := by rw [abs_of_nonneg hP0, abs_of_nonneg hbx0]
      _ ≤ |a x - b x| * 1 + 1 * |P - Q| := add_le_add
          (mul_le_mul_of_nonneg_left hP1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hbx1 (abs_nonneg _))
      _ = |a x - b x| + |P - Q| := by ring
      _ ≤ |a x - b x| + ∑ i ∈ s, |a i - b i| := add_le_add le_rfl hih

private lemma abs_pow_sub_pow_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (m : ℕ) :
    |a ^ m - b ^ m| ≤ (m : ℝ) * |a - b| := by
  have h := abs_prod_sub_prod_le (univ : Finset (Fin m)) (fun _ => a) (fun _ => b)
    (fun _ _ => ha0) (fun _ _ => ha1) (fun _ _ => hb0) (fun _ _ => hb1)
  simpa [prod_const, sum_const, nsmul_eq_mul] using h

private lemma measurePreserving_pair_eval {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) :
    MeasurePreserving (fun x : V → UnitInterval => (x u, x v))
      (Measure.pi fun _ : V => (volume : Measure UnitInterval))
      (volume.prod volume) := by
  have hm : Measurable (fun x : V → UnitInterval => (x u, x v)) :=
    (measurable_pi_apply u).prodMk (measurable_pi_apply v)
  refine ⟨hm, (Measure.prod_eq fun s t hs ht => ?_).symm⟩
  rw [Measure.map_apply hm (hs.prod ht)]
  have hpre : (fun x : V → UnitInterval => (x u, x v)) ⁻¹' (s ×ˢ t) =
      Set.univ.pi (fun w : V => if w = u then s else if w = v then t else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨hu, hv⟩ w
      by_cases hwu : w = u
      · subst hwu; simpa using hu
      · by_cases hwv : w = v
        · subst hwv; simpa [hwu] using hv
        · simp [hwu, hwv]
    · intro h
      exact ⟨by simpa using h u, by simpa [huv.symm] using h v⟩
  rw [hpre, Measure.pi_pi]
  rw [← Finset.mul_prod_erase univ _ (mem_univ u)]
  simp only [↓reduceIte]
  have hv_mem : v ∈ univ.erase u := mem_erase.mpr ⟨huv.symm, mem_univ v⟩
  rw [← Finset.mul_prod_erase (univ.erase u) _ hv_mem]
  simp only [huv.symm, ↓reduceIte]
  have hrest : ∏ w ∈ (univ.erase u).erase v,
      (volume : Measure UnitInterval) (if w = u then s else if w = v then t else Set.univ) = 1 := by
    refine Finset.prod_eq_one fun w hw => ?_
    have hwv : w ≠ v := (mem_erase.mp hw).1
    have hwu : w ≠ u := (mem_erase.mp (mem_erase.mp hw).2).1
    simp [hwu, hwv]
  rw [hrest, mul_one]

private lemma graphonEdgeDensity_mem_unit (W : LimitObjects.Graphon) :
    0 ≤ graphonEdgeDensity W ∧ graphonEdgeDensity W ≤ 1 := by
  refine ⟨integral_nonneg fun p => (W p).2.1, ?_⟩
  calc graphonEdgeDensity W
      ≤ ∫ _ : UnitInterval × UnitInterval, (1 : ℝ) ∂(volume.prod volume) :=
        integral_mono (integrable_W W) (integrable_const 1) fun p => (W p).2.2
    _ = 1 := by simp

private lemma graphonEdgeDensity_abs_sub_le (W₁ W₂ : LimitObjects.Graphon) :
    |graphonEdgeDensity W₁ - graphonEdgeDensity W₂| ≤
      ∫ p : UnitInterval × UnitInterval, |(W₁ p : ℝ) - (W₂ p : ℝ)| ∂(volume.prod volume) := by
  unfold graphonEdgeDensity
  rw [← integral_sub (integrable_W W₁) (integrable_W W₂)]
  exact abs_integral_le_integral_abs

private lemma graphonHomDensity_abs_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (W₁ W₂ : LimitObjects.Graphon) :
    |graphonHomDensity H W₁ - graphonHomDensity H W₂| ≤
      (H.edgeFinset.card : ℝ) *
        ∫ p : UnitInterval × UnitInterval, |(W₁ p : ℝ) - (W₂ p : ℝ)| ∂(volume.prod volume) := by
  let μV : Measure (V → UnitInterval) := Measure.pi fun _ => volume
  have hsub_int : ∀ e ∈ H.edgeFinset,
      Integrable (fun x : V → UnitInterval => |W₁.evalEdge x e - W₂.evalEdge x e|) μV := by
    intro e _
    have hm : Measurable (fun x : V → UnitInterval => |W₁.evalEdge x e - W₂.evalEdge x e|) :=
      (continuous_abs.measurable.comp ((measurable_evalEdge W₁ e).sub (measurable_evalEdge W₂ e)))
    refine Integrable.of_bound hm.aestronglyMeasurable 2 <| Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := evalEdge_nonneg W₁ x e
    have h2 := evalEdge_le_one W₁ x e
    have h3 := evalEdge_nonneg W₂ x e
    have h4 := evalEdge_le_one W₂ x e
    rw [abs_le]
    constructor <;> linarith
  have hdiff_int : Integrable
      (fun x : V → UnitInterval => |graphonHomIntegrand H W₁ x - graphonHomIntegrand H W₂ x|) μV :=
    ((integrable_homIntegrand H W₁).sub (integrable_homIntegrand H W₂)).abs
  calc |graphonHomDensity H W₁ - graphonHomDensity H W₂|
      = |∫ x, (graphonHomIntegrand H W₁ x - graphonHomIntegrand H W₂ x) ∂μV| := by
        unfold graphonHomDensity
        rw [← integral_sub (integrable_homIntegrand H W₁) (integrable_homIntegrand H W₂)]
    _ ≤ ∫ x, |graphonHomIntegrand H W₁ x - graphonHomIntegrand H W₂ x| ∂μV :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x, (∑ e ∈ H.edgeFinset, |W₁.evalEdge x e - W₂.evalEdge x e|) ∂μV := by
        refine integral_mono hdiff_int (integrable_finsetSum _ hsub_int) fun x => ?_
        exact abs_prod_sub_prod_le H.edgeFinset (W₁.evalEdge x) (W₂.evalEdge x)
          (fun e _ => evalEdge_nonneg W₁ x e) (fun e _ => evalEdge_le_one W₁ x e)
          (fun e _ => evalEdge_nonneg W₂ x e) (fun e _ => evalEdge_le_one W₂ x e)
    _ = ∑ e ∈ H.edgeFinset, ∫ x, |W₁.evalEdge x e - W₂.evalEdge x e| ∂μV :=
        integral_finsetSum _ hsub_int
    _ = ∑ _e ∈ H.edgeFinset,
          ∫ p : UnitInterval × UnitInterval, |(W₁ p : ℝ) - (W₂ p : ℝ)| ∂(volume.prod volume) := by
        refine Finset.sum_congr rfl fun e he => ?_
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := H.ne_of_adj (mem_edgeFinset.mp he)
          have hmp := measurePreserving_pair_eval (V := V) huv
          have hg : Measurable
              (fun p : UnitInterval × UnitInterval => |(W₁ p : ℝ) - (W₂ p : ℝ)|) :=
            (continuous_abs.measurable.comp ((measurable_val W₁).sub (measurable_val W₂)))
          calc ∫ x : V → UnitInterval, |W₁.evalEdge x s(u, v) - W₂.evalEdge x s(u, v)| ∂μV
              = ∫ x : V → UnitInterval, |(W₁ (x u, x v) : ℝ) - (W₂ (x u, x v) : ℝ)| ∂μV := rfl
            _ = ∫ p : UnitInterval × UnitInterval, |(W₁ p : ℝ) - (W₂ p : ℝ)|
                  ∂(Measure.map (fun x : V → UnitInterval => (x u, x v)) μV) :=
                (integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable).symm
            _ = ∫ p : UnitInterval × UnitInterval, |(W₁ p : ℝ) - (W₂ p : ℝ)|
                  ∂(volume.prod volume) := by rw [hmp.map_eq]
    _ = (H.edgeFinset.card : ℝ) *
          ∫ p : UnitInterval × UnitInterval, |(W₁ p : ℝ) - (W₂ p : ℝ)| ∂(volume.prod volume) := by
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma abs_sub_clamp_le {w r : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |w - max 0 (min 1 r)| ≤ |w - r| := by
  by_cases hr0 : r ≤ 0
  · rw [min_eq_right (by linarith), max_eq_left hr0, sub_zero, abs_of_nonneg hw0,
      abs_of_nonneg (by linarith)]
    linarith
  · by_cases hr1 : 1 ≤ r
    · rw [min_eq_left hr1, max_eq_right (by norm_num : (0 : ℝ) ≤ 1),
        abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private lemma exists_continuous_symm_approx (W : LimitObjects.Graphon) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : UnitInterval × UnitInterval → UnitInterval,
      Continuous g ∧ (∀ x y, g (x, y) = g (y, x)) ∧
      ∫ p : UnitInterval × UnitInterval, |(W p : ℝ) - (g p : ℝ)| ∂(volume.prod volume) ≤ ε := by
  let μ : Measure (UnitInterval × UnitInterval) := volume.prod volume
  obtain ⟨f, hf_dist, hf_int⟩ :=
    (integrable_W W).exists_boundedContinuous_integral_sub_le hε
  let clamp : ℝ → ℝ := fun r => max 0 (min 1 r)
  let gR : UnitInterval × UnitInterval → ℝ := fun p => (clamp (f p) + clamp (f p.swap)) / 2
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ r, 0 ≤ clamp r ∧ clamp r ≤ 1 := fun r =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hgR_cont : Continuous gR :=
    ((hclamp_cont.comp f.continuous).add
      (hclamp_cont.comp (f.continuous.comp continuous_swap))).div_const 2
  have hgR_mem : ∀ p, 0 ≤ gR p ∧ gR p ≤ 1 := fun p => by
    have h1 := hclamp_mem (f p)
    have h2 := hclamp_mem (f p.swap)
    constructor <;> dsimp [gR] <;> linarith
  let g : UnitInterval × UnitInterval → UnitInterval := fun p => ⟨gR p, (hgR_mem p).1, (hgR_mem p).2⟩
  refine ⟨g, hgR_cont.subtype_mk _, fun x y => Subtype.ext (by dsimp [g, gR]; ring), ?_⟩
  have hpoint : ∀ p : UnitInterval × UnitInterval,
      |(W p : ℝ) - (g p : ℝ)| ≤
        |(W p : ℝ) - f p| / 2 + |(W p.swap : ℝ) - f p.swap| / 2 := fun p => by
    have hsym : (W p.swap : ℝ) = (W p : ℝ) := by
      rcases p with ⟨x, y⟩
      exact congrArg Subtype.val (W.symmetric y x)
    have h1 := abs_sub_clamp_le (W p).2.1 (W p).2.2 (r := f p)
    have h2 := abs_sub_clamp_le (W p.swap).2.1 (W p.swap).2.2 (r := f p.swap)
    calc |(W p : ℝ) - (g p : ℝ)|
        = |((W p : ℝ) - clamp (f p)) / 2 + ((W p.swap : ℝ) - clamp (f p.swap)) / 2| := by
          dsimp [g, gR]; rw [hsym]; ring_nf
      _ ≤ |((W p : ℝ) - clamp (f p)) / 2| + |((W p.swap : ℝ) - clamp (f p.swap)) / 2| :=
          abs_add_le _ _
      _ = |(W p : ℝ) - clamp (f p)| / 2 + |(W p.swap : ℝ) - clamp (f p.swap)| / 2 := by
          rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ |(W p : ℝ) - f p| / 2 + |(W p.swap : ℝ) - f p.swap| / 2 := by linarith
  have hint_lhs : Integrable (fun p : UnitInterval × UnitInterval => |(W p : ℝ) - (g p : ℝ)|) μ :=
    ((integrable_W W).sub (hgR_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace gR))).abs
  have hint_f : Integrable (fun p : UnitInterval × UnitInterval => |(W p : ℝ) - f p|) μ :=
    ((integrable_W W).sub hf_int).abs
  have hmp_swap : MeasurePreserving Prod.swap μ μ := Measure.measurePreserving_swap
  have hint_f_swap : Integrable
      (fun p : UnitInterval × UnitInterval => |(W p.swap : ℝ) - f p.swap|) μ :=
    Integrable.comp_measurable (by rw [hmp_swap.map_eq]; exact hint_f) measurable_swap
  have hswap_eq : ∫ p, |(W p.swap : ℝ) - f p.swap| ∂μ = ∫ p, |(W p : ℝ) - f p| ∂μ := by
    calc ∫ p, |(W p.swap : ℝ) - f p.swap| ∂μ
        = ∫ p, |(W p : ℝ) - f p| ∂(Measure.map Prod.swap μ) :=
          (integral_map measurable_swap.aemeasurable
            (by rw [hmp_swap.map_eq]; exact hint_f.aestronglyMeasurable)).symm
      _ = ∫ p, |(W p : ℝ) - f p| ∂μ := by rw [hmp_swap.map_eq]
  calc ∫ p, |(W p : ℝ) - (g p : ℝ)| ∂μ
      ≤ ∫ p, (|(W p : ℝ) - f p| / 2 + |(W p.swap : ℝ) - f p.swap| / 2) ∂μ :=
        integral_mono hint_lhs ((hint_f.div_const 2).add (hint_f_swap.div_const 2)) hpoint
    _ = (∫ p, |(W p : ℝ) - f p| ∂μ) / 2 + (∫ p, |(W p.swap : ℝ) - f p.swap| ∂μ) / 2 := by
        rw [integral_add (hint_f.div_const 2) (hint_f_swap.div_const 2),
          integral_div, integral_div]
    _ = ∫ p, |(W p : ℝ) - f p| ∂μ := by rw [hswap_eq]; ring
    _ = ∫ p, ‖(W p : ℝ) - f p‖ ∂μ := by simp [Real.norm_eq_abs]
    _ ≤ ε := hf_dist

private noncomputable def binIdx (N : ℕ) (hN : 0 < N) (x : UnitInterval) : Fin N :=
  ⟨min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1), by omega⟩

private noncomputable def binPt (N : ℕ) (hN : 0 < N) (i : Fin N) : UnitInterval :=
  ⟨(i.val : ℝ) / N, by positivity, by
    have hi : (i.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast i.isLt.le
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    exact (div_le_one hNpos).mpr hi⟩

private lemma dist_binPt_binIdx_le (N : ℕ) (hN : 0 < N) (x : UnitInterval) :
    dist x (binPt N hN (binIdx N hN x)) ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Subtype.dist_eq, Real.dist_eq]
  change |(x : ℝ) - ((min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1) : ℕ) : ℝ) / N| ≤ 1 / N
  by_cases hx1 : (x : ℝ) < 1
  · have hlt : (N : ℝ) * (x : ℝ) < (N : ℝ) := by nlinarith
    have hfl : ⌊(N : ℝ) * (x : ℝ)⌋₊ < N := (Nat.floor_lt (mul_nonneg hNpos.le x.2.1)).mpr hlt
    have hmin : min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1) = ⌊(N : ℝ) * (x : ℝ)⌋₊ := min_eq_left (by omega)
    rw [hmin]
    have hlo : (⌊(N : ℝ) * (x : ℝ)⌋₊ : ℝ) ≤ (N : ℝ) * (x : ℝ) :=
      Nat.floor_le (mul_nonneg hNpos.le x.2.1)
    have hhi : (N : ℝ) * (x : ℝ) < (⌊(N : ℝ) * (x : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsub0 : 0 ≤ (x : ℝ) - (⌊(N : ℝ) * (x : ℝ)⌋₊ : ℝ) / N := by
      rw [sub_nonneg, div_le_iff₀ hNpos]; linarith
    have hsub1 : (x : ℝ) - (⌊(N : ℝ) * (x : ℝ)⌋₊ : ℝ) / N ≤ 1 / N := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos]; linarith
    rw [abs_of_nonneg hsub0]
    exact hsub1
  · have hx_eq : (x : ℝ) = 1 := le_antisymm x.2.2 (not_lt.mp hx1)
    rw [hx_eq, mul_one, Nat.floor_natCast, min_eq_right (by omega : N - 1 ≤ N)]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]
    rw [hcast]
    have heq : (1 : ℝ) - ((N : ℝ) - 1) / (N : ℝ) = 1 / (N : ℝ) := by field_simp; ring
    rw [heq, abs_of_pos (by positivity)]

private lemma binIdx_preimage_and_vol (N : ℕ) (hN : 0 < N) (i : Fin N) :
    MeasurableSet (binIdx N hN ⁻¹' {i}) ∧
      (volume : Measure UnitInterval) (binIdx N hN ⁻¹' {i}) = (N : ENNReal)⁻¹ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hinv : ENNReal.ofReal (1 / (N : ℝ)) = (N : ENNReal)⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hNpos, ENNReal.ofReal_natCast]
  by_cases hi : i.val + 1 < N
  · let lo : UnitInterval := binPt N hN i
    let hiPt : UnitInterval := ⟨((i.val + 1 : ℕ) : ℝ) / N, by positivity,
      (div_le_one hNpos).mpr (by exact_mod_cast hi.le)⟩
    have hset : binIdx N hN ⁻¹' {i} = Set.Ico lo hiPt := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico, Fin.ext_iff, binIdx]
      change min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1) = i.val ↔
        (i.val : ℝ) / N ≤ (x : ℝ) ∧ (x : ℝ) < ((i.val + 1 : ℕ) : ℝ) / N
      have hmin_iff : min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1) = i.val ↔
          ⌊(N : ℝ) * (x : ℝ)⌋₊ = i.val := by omega
      rw [hmin_iff, Nat.floor_eq_iff (mul_nonneg hNpos.le x.2.1), div_le_iff₀ hNpos,
        lt_div_iff₀ hNpos]
      push_cast
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hset]
    refine ⟨measurableSet_Ico, ?_⟩
    rw [unitInterval.volume_Ico]
    have hdiff : (hiPt : ℝ) - (lo : ℝ) = 1 / (N : ℝ) := by
      dsimp [hiPt, lo, binPt]
      push_cast
      field_simp
      ring
    rw [hdiff, hinv]
  · have hi_eq : i.val = N - 1 := by omega
    let lo : UnitInterval := binPt N hN i
    have hset : binIdx N hN ⁻¹' {i} = Set.Ici lo := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ici, Fin.ext_iff, binIdx]
      change min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1) = i.val ↔ (i.val : ℝ) / N ≤ (x : ℝ)
      rw [hi_eq]
      have hmin_iff : min ⌊(N : ℝ) * (x : ℝ)⌋₊ (N - 1) = N - 1 ↔
          N - 1 ≤ ⌊(N : ℝ) * (x : ℝ)⌋₊ := by omega
      rw [hmin_iff, Nat.le_floor_iff (mul_nonneg hNpos.le x.2.1), div_le_iff₀ hNpos]
      constructor <;> intro h <;> linarith
    rw [hset]
    refine ⟨measurableSet_Ici, ?_⟩
    rw [unitInterval.volume_Ici]
    have hdiff : 1 - (lo : ℝ) = 1 / (N : ℝ) := by
      dsimp [lo, binPt]
      rw [hi_eq, Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]
      field_simp
      ring
    rw [hdiff, hinv]

private lemma measurable_binIdx (N : ℕ) (hN : 0 < N) : Measurable (binIdx N hN) := by
  intro s _
  have hs : binIdx N hN ⁻¹' s = ⋃ i ∈ s, binIdx N hN ⁻¹' {i} := by ext x; simp
  rw [hs]
  exact MeasurableSet.biUnion (Set.to_countable s) fun i _ =>
    (binIdx_preimage_and_vol N hN i).1

private lemma measurePreserving_binIdx (N : ℕ) (hN : 0 < N) :
    MeasurePreserving (binIdx N hN) (volume : Measure UnitInterval)
      (((N : ENNReal)⁻¹) • Measure.count) := by
  refine ⟨measurable_binIdx N hN, Measure.ext_of_singleton fun i => ?_⟩
  rw [Measure.map_apply (measurable_binIdx N hN) (measurableSet_singleton i),
    (binIdx_preimage_and_vol N hN i).2]
  simp [Measure.smul_apply]

private lemma discreteMeasurableSpace_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] : DiscreteMeasurableSpace α :=
  ⟨fun s => by
    have hs : s = ⋃ a ∈ s, {a} := by ext x; simp
    rw [hs]
    exact MeasurableSet.biUnion (Set.to_countable s) fun a _ => measurableSet_singleton a⟩

private lemma measurable_of_finite {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f := by
  intro s _
  have hs : f ⁻¹' s = ⋃ a ∈ f ⁻¹' s, {a} := by ext x; simp
  rw [hs]
  exact MeasurableSet.biUnion (Set.to_countable _) fun a _ => measurableSet_singleton a

private lemma measurable_stepFun {N : ℕ} (f : UnitInterval → Fin N) (hf : Measurable f)
    (h : Fin N × Fin N → UnitInterval) :
    Measurable (fun p : UnitInterval × UnitInterval => h (f p.1, f p.2)) :=
  (measurable_of_finite h).comp ((hf.comp measurable_fst).prodMk (hf.comp measurable_snd))

private noncomputable def stepGraphon (N : ℕ) (hN : 0 < N)
    (g : UnitInterval × UnitInterval → UnitInterval) (hg_sym : ∀ x y, g (x, y) = g (y, x)) :
    LimitObjects.Graphon where
  toFun p := g (binPt N hN (binIdx N hN p.1), binPt N hN (binIdx N hN p.2))
  measurable := measurable_stepFun (binIdx N hN) (measurable_binIdx N hN)
    (fun q => g (binPt N hN q.1, binPt N hN q.2))
  symmetric _ _ := hg_sym _ _

private lemma graphonEdgeDensity_stepGraphon (N : ℕ) (hN : 0 < N)
    (g : UnitInterval × UnitInterval → UnitInterval) (hg_sym : ∀ x y, g (x, y) = g (y, x)) :
    graphonEdgeDensity (stepGraphon N hN g hg_sym) =
      (∑ i : Fin N, ∑ j : Fin N, (g (binPt N hN i, binPt N hN j) : ℝ)) / (N : ℝ) ^ 2 := by
  let μN : Measure (Fin N) := ((N : ENNReal)⁻¹) • Measure.count
  have hmp : MeasurePreserving (binIdx N hN) (volume : Measure UnitInterval) μN :=
    measurePreserving_binIdx N hN
  have hμN_prob : IsProbabilityMeasure μN := by
    refine ⟨?_⟩
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  have hmp2 : MeasurePreserving (Prod.map (binIdx N hN) (binIdx N hN))
      (volume.prod volume) (μN.prod μN) := hmp.prod hmp
  let f : Fin N × Fin N → ℝ := fun q => (g (binPt N hN q.1, binPt N hN q.2) : ℝ)
  have hf_meas : Measurable f := measurable_of_finite f
  have hf_int : Integrable f (μN.prod μN) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1 <| Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_of_nonneg (g _).2.1]
      exact (g _).2.2
  have : DiscreteMeasurableSpace (Fin N × Fin N) := discreteMeasurableSpace_of_finite
  calc graphonEdgeDensity (stepGraphon N hN g hg_sym)
      = ∫ p : UnitInterval × UnitInterval,
          f (Prod.map (binIdx N hN) (binIdx N hN) p) ∂(volume.prod volume) := rfl
    _ = ∫ q : Fin N × Fin N, f q ∂(μN.prod μN) := by
        rw [← hmp2.map_eq, integral_map hmp2.measurable.aemeasurable hf_meas.aestronglyMeasurable]
    _ = ∑ q : Fin N × Fin N, ((μN.prod μN).real {q}) • f q := integral_fintype hf_int
    _ = ∑ q : Fin N × Fin N, ((N : ℝ) ^ 2)⁻¹ * f q := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [smul_eq_mul, Measure.real_def]
        congr 1
        have hsing : ({q} : Set (Fin N × Fin N)) = {q.1} ×ˢ {q.2} := by
          ext ⟨a, b⟩; simp [Prod.ext_iff]
        rw [hsing, Measure.prod_prod]
        simp [μN, Measure.smul_apply, sq]
    _ = (∑ i : Fin N, ∑ j : Fin N, (g (binPt N hN i, binPt N hN j) : ℝ)) / (N : ℝ) ^ 2 := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type, div_eq_inv_mul]

private lemma graphonHomDensity_stepGraphon {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (N : ℕ) (hN : 0 < N)
    (g : UnitInterval × UnitInterval → UnitInterval) (hg_sym : ∀ x y, g (x, y) = g (y, x)) :
    graphonHomDensity H (stepGraphon N hN g hg_sym) =
      (∑ φ : V → Fin N, ∏ e ∈ H.edgeFinset,
        evalEdgeM (fun i j => (g (binPt N hN i, binPt N hN j) : ℝ))
          (fun _ _ => congrArg Subtype.val (hg_sym _ _)) φ e) /
        (N : ℝ) ^ Fintype.card V := by
  let μN : Measure (Fin N) := ((N : ENNReal)⁻¹) • Measure.count
  have hmp : MeasurePreserving (binIdx N hN) (volume : Measure UnitInterval) μN :=
    measurePreserving_binIdx N hN
  have hμN_prob : IsProbabilityMeasure μN := by
    refine ⟨?_⟩
    rw [← hmp.map_eq, Measure.map_apply hmp.measurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  let M : Matrix (Fin N) (Fin N) ℝ := fun i j => (g (binPt N hN i, binPt N hN j) : ℝ)
  have hMsym : ∀ i j, M i j = M j i := fun i j => congrArg Subtype.val (hg_sym _ _)
  let F : (V → Fin N) → ℝ := fun φ => ∏ e ∈ H.edgeFinset, evalEdgeM M hMsym φ e
  have hmp_pi : MeasurePreserving (fun (x : V → UnitInterval) v => binIdx N hN (x v))
      (Measure.pi fun _ : V => (volume : Measure UnitInterval))
      (Measure.pi fun _ : V => μN) :=
    measurePreserving_pi _ _ fun _ => hmp
  have hF_meas : Measurable F := measurable_of_finite F
  have hF_int : Integrable F (Measure.pi fun _ : V => μN) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable 1 <| Filter.Eventually.of_forall fun φ => ?_
    have h0 : 0 ≤ F φ := Finset.prod_nonneg fun e _ => by
      induction e using Sym2.ind with | _ u v => exact (g _).2.1
    have h1 : F φ ≤ 1 := SidorenkoConjecture.prod_le_one_real
      (fun e _ => by induction e using Sym2.ind with | _ u v => exact (g _).2.1)
      (fun e _ => by induction e using Sym2.ind with | _ u v => exact (g _).2.2)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hcomp : ∀ x : V → UnitInterval,
      graphonHomIntegrand H (stepGraphon N hN g hg_sym) x = F (fun v => binIdx N hN (x v)) := by
    intro x
    refine Finset.prod_congr rfl fun e _ => ?_
    induction e using Sym2.ind with | _ u v => rfl
  have : DiscreteMeasurableSpace (V → Fin N) := discreteMeasurableSpace_of_finite
  calc graphonHomDensity H (stepGraphon N hN g hg_sym)
      = ∫ x : V → UnitInterval, F (fun v => binIdx N hN (x v))
          ∂(Measure.pi fun _ : V => (volume : Measure UnitInterval)) := by
        unfold graphonHomDensity
        simp_rw [hcomp]
    _ = ∫ φ : V → Fin N, F φ ∂(Measure.pi fun _ : V => μN) := by
        rw [← hmp_pi.map_eq, integral_map hmp_pi.measurable.aemeasurable
          hF_meas.aestronglyMeasurable]
    _ = ∑ φ : V → Fin N, ((Measure.pi fun _ : V => μN).real {φ}) • F φ :=
        integral_fintype hF_int
    _ = ∑ φ : V → Fin N, ((N : ℝ) ^ Fintype.card V)⁻¹ * F φ := by
        refine Finset.sum_congr rfl fun φ _ => ?_
        rw [smul_eq_mul, Measure.real_def, Measure.pi_singleton]
        congr 1
        simp [μN, Measure.smul_apply, Finset.prod_const]
    _ = (∑ φ : V → Fin N, F φ) / (N : ℝ) ^ Fintype.card V := by
        rw [← Finset.mul_sum, div_eq_inv_mul]

theorem graphon_of_weighted_matrix
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hmat : ∀ (N : ℕ) (_ : 0 < N) (M : Matrix (Fin N) (Fin N) ℝ),
      (∀ i j, 0 ≤ M i j) → (∀ i j, M i j ≤ 1) → (hMsym : ∀ i j, M i j = M j i) →
      ((∑ i : Fin N, ∑ j : Fin N, M i j) / (N : ℝ) ^ 2) ^ H.edgeFinset.card ≤
        (∑ φ : V → Fin N, ∏ e ∈ H.edgeFinset, evalEdgeM M hMsym φ e) /
          (N : ℝ) ^ Fintype.card V)
    (W : LimitObjects.Graphon) :
    (graphonEdgeDensity W) ^ H.edgeFinset.card ≤ graphonHomDensity H W := by
  apply le_of_forall_pos_le_add
  intro η hη
  let m : ℕ := H.edgeFinset.card
  let ε : ℝ := η / (4 * (m : ℝ) + 1)
  have hε : 0 < ε := div_pos hη (by positivity)
  obtain ⟨g, hg_cont, hg_sym, hg_dist⟩ := exists_continuous_symm_approx W hε
  have hg_uc : UniformContinuous (fun p : UnitInterval × UnitInterval => (g p : ℝ)) :=
    CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp hg_cont)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hg_uc ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt hδ
  let N : ℕ := N0 + 1
  have hN : 0 < N := Nat.succ_pos N0
  have hN_inv : 1 / (N : ℝ) < δ := by
    have : ((N0 : ℝ) + 1) = (N : ℝ) := by push_cast [N]; rfl
    rwa [this] at hN0
  let stepW := stepGraphon N hN g hg_sym
  have hstep_dist : ∀ p : UnitInterval × UnitInterval, |(g p : ℝ) - (stepW p : ℝ)| ≤ ε := by
    intro p
    have hd : dist p (binPt N hN (binIdx N hN p.1), binPt N hN (binIdx N hN p.2)) < δ := by
      rw [Prod.dist_eq]
      exact max_lt ((dist_binPt_binIdx_le N hN p.1).trans_lt hN_inv)
        ((dist_binPt_binIdx_le N hN p.2).trans_lt hN_inv)
    have hlt := huc hd
    rw [Real.dist_eq] at hlt
    exact hlt.le
  have hL1 : ∫ p : UnitInterval × UnitInterval,
      |(W p : ℝ) - (stepW p : ℝ)| ∂(volume.prod volume) ≤ 2 * ε := by
    have h1 : Integrable (fun p : UnitInterval × UnitInterval => |(W p : ℝ) - (stepW p : ℝ)|)
        (volume.prod volume) := ((integrable_W W).sub (integrable_W stepW)).abs
    have h2 : Integrable (fun p : UnitInterval × UnitInterval => |(W p : ℝ) - (g p : ℝ)|)
        (volume.prod volume) :=
      ((integrable_W W).sub ((continuous_subtype_val.comp hg_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).abs
    calc ∫ p, |(W p : ℝ) - (stepW p : ℝ)| ∂(volume.prod volume)
        ≤ ∫ p, (|(W p : ℝ) - (g p : ℝ)| + ε) ∂(volume.prod volume) := by
          refine integral_mono h1 (h2.add (integrable_const ε)) fun p => ?_
          calc |(W p : ℝ) - (stepW p : ℝ)|
              = |((W p : ℝ) - (g p : ℝ)) + ((g p : ℝ) - (stepW p : ℝ))| := by ring_nf
            _ ≤ |(W p : ℝ) - (g p : ℝ)| + |(g p : ℝ) - (stepW p : ℝ)| := abs_add_le _ _
            _ ≤ |(W p : ℝ) - (g p : ℝ)| + ε := add_le_add le_rfl (hstep_dist p)
      _ = (∫ p, |(W p : ℝ) - (g p : ℝ)| ∂(volume.prod volume)) + ε := by
          rw [integral_add h2 (integrable_const ε)]
          simp
      _ ≤ ε + ε := add_le_add hg_dist le_rfl
      _ = 2 * ε := by ring
  have hstep_ineq : (graphonEdgeDensity stepW) ^ m ≤ graphonHomDensity H stepW := by
    rw [graphonEdgeDensity_stepGraphon, graphonHomDensity_stepGraphon]
    exact hmat N hN (fun i j => (g (binPt N hN i, binPt N hN j) : ℝ))
      (fun i j => (g _).2.1) (fun i j => (g _).2.2) (fun i j => congrArg Subtype.val (hg_sym _ _))
  have h1 : |(graphonEdgeDensity W) ^ m - (graphonEdgeDensity stepW) ^ m| ≤ 2 * (m : ℝ) * ε := by
    have hb1 := graphonEdgeDensity_mem_unit W
    have hb2 := graphonEdgeDensity_mem_unit stepW
    calc |(graphonEdgeDensity W) ^ m - (graphonEdgeDensity stepW) ^ m|
        ≤ (m : ℝ) * |graphonEdgeDensity W - graphonEdgeDensity stepW| :=
          abs_pow_sub_pow_le hb1.1 hb1.2 hb2.1 hb2.2 m
      _ ≤ (m : ℝ) * ∫ p, |(W p : ℝ) - (stepW p : ℝ)| ∂(volume.prod volume) :=
          mul_le_mul_of_nonneg_left (graphonEdgeDensity_abs_sub_le W stepW) (Nat.cast_nonneg m)
      _ ≤ (m : ℝ) * (2 * ε) := mul_le_mul_of_nonneg_left hL1 (Nat.cast_nonneg m)
      _ = 2 * (m : ℝ) * ε := by ring
  have h2 : |graphonHomDensity H W - graphonHomDensity H stepW| ≤ 2 * (m : ℝ) * ε := by
    calc |graphonHomDensity H W - graphonHomDensity H stepW|
        ≤ (m : ℝ) * ∫ p, |(W p : ℝ) - (stepW p : ℝ)| ∂(volume.prod volume) :=
          graphonHomDensity_abs_sub_le H W stepW
      _ ≤ (m : ℝ) * (2 * ε) := mul_le_mul_of_nonneg_left hL1 (Nat.cast_nonneg m)
      _ = 2 * (m : ℝ) * ε := by ring
  have h4m : 4 * (m : ℝ) * ε ≤ η := by
    dsimp [ε]
    rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (m : ℝ) + 1)]
    nlinarith
  have h1' := (abs_le.mp h1).2
  have h2' := (abs_le.mp h2).1
  linarith

/- ### Part 2: Weighted finite matrix tree-entropy proof -/

private lemma gibbs_le_log_sum {X : Type*} [Fintype X] (p w : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hw : ∀ x, 0 ≤ w x) (hsupp : ∀ x, w x = 0 → p x = 0)
    (h1 : ∑ x, p x = 1) :
    0 < ∑ x, w x ∧ ∑ x, p x * Real.log (w x / p x) ≤ Real.log (∑ x, w x) := by
  set Z : ℝ := ∑ x, w x
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun x _ => hw x
  have hZpos : 0 < Z := by
    refine lt_of_le_of_ne hZ0 fun hZ => ?_
    have hw0 : ∀ x ∈ (univ : Finset X), w x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hw x).mp hZ.symm
    have hp0 : ∑ x : X, p x = 0 :=
      Finset.sum_eq_zero fun x hx => hsupp x (hw0 x hx)
    linarith
  refine ⟨hZpos, ?_⟩
  have hpt : ∀ x : X, p x * Real.log (w x / p x) ≤ w x / Z - p x + p x * Real.log Z := by
    intro x
    by_cases hpx : p x = 0
    · simp only [hpx, zero_mul, sub_zero, add_zero]
      exact div_nonneg (hw x) hZpos.le
    · have hpx_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
      have hwx_ne : w x ≠ 0 := fun h => hpx (hsupp x h)
      have hwx_pos : 0 < w x := lt_of_le_of_ne (hw x) (Ne.symm hwx_ne)
      have hr : 0 < w x / (p x * Z) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hr
      rw [← div_div, Real.log_div (div_ne_zero hwx_ne hpx) hZpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpx_pos.le
      have hsimp : p x * (w x / p x / Z - 1) = w x / Z - p x := by
        field_simp
      rw [hsimp] at hmul
      linarith
  calc ∑ x : X, p x * Real.log (w x / p x)
      ≤ ∑ x : X, (w x / Z - p x + p x * Real.log Z) :=
        Finset.sum_le_sum fun x _ => hpt x
    _ = (∑ x : X, w x) / Z - (∑ x : X, p x) + (∑ x : X, p x) * Real.log Z := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    _ = Real.log Z := by
        change Z / Z - (∑ x : X, p x) + (∑ x : X, p x) * Real.log Z = Real.log Z
        rw [div_self hZpos.ne', h1]
        ring

private def deg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, M i j

private def mass {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, deg M i

private noncomputable def law {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  deg M i / mass M

private noncomputable def growth {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin N, law M i * Real.log (deg M i)

private def weight {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (hMsym : ∀ i j, M i j = M j i) (φ : V → Fin N) : ℝ :=
  ∏ e ∈ H.edgeFinset, evalEdgeM M hMsym φ e

private lemma deg_nonneg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) (i : Fin N) : 0 ≤ deg M i :=
  Finset.sum_nonneg fun j _ => hM0 i j

private lemma weight_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) ℝ) (hM0 : ∀ i j, 0 ≤ M i j)
    (hMsym : ∀ i j, M i j = M j i) (φ : V → Fin N) : 0 ≤ weight H M hMsym φ :=
  Finset.prod_nonneg fun e _ => by
    induction e using Sym2.ind with | _ u v => exact hM0 _ _

private lemma eq_zero_of_deg_eq_zero {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) {i : Fin N} (h : deg M i = 0) (j : Fin N) : M i j = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hM0 i k).mp h j (mem_univ j)

private lemma law_nonneg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) (hm : 0 < mass M) (i : Fin N) : 0 ≤ law M i :=
  div_nonneg (deg_nonneg M hM0 i) hm.le

private lemma law_sum {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (hm : 0 < mass M) :
    ∑ i : Fin N, law M i = 1 := by
  simp only [law, ← sum_div]
  exact div_self hm.ne'

private lemma law_entropy {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (hm : 0 < mass M) :
    ∑ i : Fin N, law M i * Real.log (1 / law M i) = Real.log (mass M) - growth M := by
  unfold growth
  conv_rhs => rw [← one_mul (Real.log (mass M)), ← law_sum M hm, sum_mul]
  rw [← sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hd : deg M i = 0
  · simp [law, hd]
  · have h1 : 1 / law M i = mass M / deg M i := by unfold law; field_simp
    rw [h1, Real.log_div hm.ne' hd]
    ring

private lemma weighted_stationary {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) (hMsym : ∀ i j, M i j = M j i) (b : Fin N → ℝ) :
    ∑ i : Fin N, law M i * ((∑ j : Fin N, M i j * b j) / deg M i) =
      ∑ i : Fin N, law M i * b i := by
  calc ∑ i : Fin N, law M i * ((∑ j : Fin N, M i j * b j) / deg M i)
      = ∑ i : Fin N, (∑ j : Fin N, M i j * b j) / mass M := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hd : deg M i = 0
        · have hrow : ∑ j : Fin N, M i j * b j = 0 :=
            Finset.sum_eq_zero fun j _ => by rw [eq_zero_of_deg_eq_zero M hM0 hd j, zero_mul]
          simp [law, hd, hrow]
        · unfold law; field_simp
    _ = (∑ i : Fin N, ∑ j : Fin N, M i j * b j) / mass M := (Finset.sum_div _ _ _).symm
    _ = (∑ j : Fin N, ∑ i : Fin N, M i j * b j) / mass M := by rw [Finset.sum_comm]
    _ = (∑ j : Fin N, deg M j * b j) / mass M := by
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [deg, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by rw [hMsym i j]
    _ = ∑ j : Fin N, law M j * b j := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by unfold law; ring

private def leafFunEquiv {V : Type*} [DecidableEq V] {N : ℕ} (v : V) :
    (V → Fin N) ≃ (↑(({v} : Set V)ᶜ) → Fin N) × Fin N where
  toFun φ := (fun x => φ x.val, φ v)
  invFun p x := if h : x = v then p.2 else p.1 ⟨x, h⟩
  left_inv φ := by
    ext x
    by_cases h : x = v <;> simp [h]
  right_inv := by
    rintro ⟨f, y⟩
    refine Prod.ext ?_ (by simp)
    funext x
    exact dite_eq_right (show x.val ≠ v from x.property)

private lemma treeRemoveLeaf {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (ht : H.IsTree) :
    ∃ (v : V) (u : ↑(({v} : Set V)ᶜ)), H.Adj v u ∧
      (∀ w, H.Adj v w → w = ↑u) ∧ (H.induce ({v} : Set V)ᶜ).IsTree ∧
      Fintype.card (↑(({v} : Set V)ᶜ)) + 1 = Fintype.card V := by
  obtain ⟨v, hv⟩ := ht.exists_vert_degree_one_of_nontrivial
  obtain ⟨u, hu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  refine ⟨v, ⟨u, hu.ne.symm⟩, hu, huniq, ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hv,
    ht.isAcyclic.induce _⟩, ?_⟩
  rw [Fintype.card_compl_set, @Fintype.card_unique ↑({v} : Set V)]
  exact Nat.sub_add_cancel Fintype.card_pos

private lemma weight_leaf_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (v : V) (u : ↑(({v} : Set V)ᶜ)) (hu : H.Adj v u) (hun : ∀ w, H.Adj v w → w = ↑u)
    {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (hMsym : ∀ i j, M i j = M j i)
    [DecidableRel (H.induce ({v} : Set V)ᶜ).Adj]
    (f : ↑(({v} : Set V)ᶜ) → Fin N) (y : Fin N) :
    weight H M hMsym ((leafFunEquiv v).symm (f, y)) =
      weight (H.induce ({v} : Set V)ᶜ) M hMsym f * M (f u) y := by
  let J := H.induce ({v} : Set V)ᶜ
  let emb : Sym2 ↑(({v} : Set V)ᶜ) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hnotmem : s(v, (u : V)) ∉ J.edgeFinset.map emb := by
    intro hmem
    rcases mem_map.mp hmem with ⟨e, _, heq⟩
    induction e using Sym2.ind with
    | _ a b =>
      change Sym2.map Subtype.val s(a, b) = s(v, (u : V)) at heq
      rw [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact a.property ha
      · exact b.property hb
  have hedge : H.edgeFinset = insert s(v, (u : V)) (J.edgeFinset.map emb) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeFinset, mem_edgeSet, mem_insert, mem_map]
      constructor
      · intro hab
        by_cases ha : a = v
        · subst ha
          left
          rw [hun b hab]
        · by_cases hb : b = v
          · subst hb
            left
            rw [hun a hab.symm, Sym2.eq_swap]
          · right
            refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
            rw [mem_edgeFinset, mem_edgeSet]
            exact hab
      · rintro (heq | ⟨e', he', heq⟩)
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hu
          · exact hu.symm
        · induction e' using Sym2.ind with
          | _ x y =>
            change Sym2.map Subtype.val s(x, y) = s(a, b) at heq
            rw [Sym2.map_mk, Sym2.eq_iff] at heq
            have hxy : H.Adj x.val y.val := mem_edgeFinset.mp he'
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxy
            · exact hxy.symm
  unfold weight
  rw [hedge, prod_insert hnotmem, prod_map, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ a b =>
      change evalEdgeM M hMsym ((leafFunEquiv v).symm (f, y)) s(a.val, b.val) = M (f a) (f b)
      change M (if h : a.val = v then y else f ⟨a.val, h⟩)
        (if h : b.val = v then y else f ⟨b.val, h⟩) = M (f a) (f b)
      have ha : a.val ≠ v := a.property
      have hb : b.val ≠ v := b.property
      rw [dite_eq_right ha, dite_eq_right hb]
  · change M (if h : v = v then y else f ⟨v, h⟩)
      (if h : (u : V) = v then y else f ⟨u, h⟩) = M (f u) y
    have hu' : (u : V) ≠ v := u.property
    rw [dite_eq_left rfl, dite_eq_right hu', hMsym]

private def HasWeightedLaw {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hMsym : ∀ i j, M i j = M j i)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  ∃ p : (V → Fin N) → ℝ,
    (∀ φ, 0 ≤ p φ) ∧
    (∀ φ, weight H M hMsym φ = 0 → p φ = 0) ∧
    (∀ φ x, deg M (φ x) = 0 → p φ = 0) ∧
    (∀ x (b : Fin N → ℝ), ∑ φ, p φ * b (φ x) = ∑ i, law M i * b i) ∧
    ∑ φ, p φ * Real.log (weight H M hMsym φ / p φ) =
      Real.log (mass M) + ((Fintype.card V : ℝ) - 2) * growth M

private lemma law_singleton {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) (hMsym : ∀ i j, M i j = M j i) (hm : 0 < mass M)
    {V : Type*} [Fintype V] [DecidableEq V] [Subsingleton V] [Nonempty V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : HasWeightedLaw M hMsym H := by
  let r : V := Classical.arbitrary V
  let : Unique V := ⟨⟨r⟩, fun _ => Subsingleton.elim _ _⟩
  let e : (V → Fin N) ≃ Fin N :=
    { toFun := fun φ => φ r
      invFun := fun i _ => i
      left_inv := fun φ => by funext x; exact congrArg φ (Subsingleton.elim r x)
      right_inv := fun _ => rfl }
  have hedge : H.edgeFinset = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro ed hed
    induction ed using Sym2.ind with
    | _ a b => exact H.ne_of_adj (mem_edgeFinset.mp hed) (Subsingleton.elim a b)
  have hw1 : ∀ φ : V → Fin N, weight H M hMsym φ = 1 := fun φ => by
    unfold weight; rw [hedge, prod_empty]
  refine ⟨fun φ => law M (e φ), fun φ => law_nonneg M hM0 hm (e φ), ?_, ?_, ?_, ?_⟩
  · intro φ hw
    rw [hw1] at hw
    norm_num at hw
  · intro φ x hd
    rw [Subsingleton.elim x r] at hd
    change deg M (φ r) / mass M = 0
    simp [hd]
  · intro x b
    rw [Subsingleton.elim x r]
    exact e.sum_comp (fun i => law M i * b i)
  · simp_rw [hw1]
    rw [e.sum_comp (fun i => law M i * Real.log (1 / law M i)), law_entropy M hm,
      @Fintype.card_unique V]
    push_cast
    ring

private lemma law_attach {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) (hMsym : ∀ i j, M i j = M j i)
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (v : V) (u : ↑(({v} : Set V)ᶜ)) (hu : H.Adj v u) (hun : ∀ w, H.Adj v w → w = ↑u)
    (hc : Fintype.card ↑(({v} : Set V)ᶜ) + 1 = Fintype.card V)
    [DecidableRel (H.induce ({v} : Set V)ᶜ).Adj]
    (ih : HasWeightedLaw M hMsym (H.induce ({v} : Set V)ᶜ)) : HasWeightedLaw M hMsym H := by
  let J := H.induce ({v} : Set V)ᶜ
  let e := leafFunEquiv (N := N) v
  obtain ⟨p, hp, hsupp_w, hsupp_deg, hM, hE⟩ := ih
  let q' : (↑(({v} : Set V)ᶜ) → Fin N) × Fin N → ℝ :=
    fun z => p z.1 * (M (z.1 u) z.2 / deg M (z.1 u))
  have transport (b : (V → Fin N) → ℝ) :
      ∑ φ, b φ = ∑ f : ↑(({v} : Set V)ᶜ) → Fin N, ∑ y : Fin N, b (e.symm (f, y)) := by
    rw [← Fintype.sum_prod_type' (fun f y => b (e.symm (f, y)))]
    exact (e.symm.sum_comp b).symm
  have hsum_trans : ∀ f : ↑(({v} : Set V)ᶜ) → Fin N,
      p f * ((∑ y : Fin N, M (f u) y) / deg M (f u)) = p f := fun f => by
    change p f * (deg M (f u) / deg M (f u)) = p f
    by_cases hd : deg M (f u) = 0
    · simp [hsupp_deg f u hd]
    · rw [div_self hd, mul_one]
  refine ⟨fun φ => q' (e φ),
    fun φ => mul_nonneg (hp _) (div_nonneg (hM0 _ _) (deg_nonneg M hM0 _)), ?_, ?_, ?_, ?_⟩
  · intro φ hw
    have hφ : φ = e.symm (e φ) := (e.symm_apply_apply φ).symm
    rw [hφ, weight_leaf_eq H v u hu hun M hMsym (e φ).1 (e φ).2] at hw
    rcases mul_eq_zero.mp hw with hwJ | hMy
    · dsimp [q']
      rw [hsupp_w _ hwJ, zero_mul]
    · dsimp [q']
      rw [hMy, zero_div, mul_zero]
  · intro φ x hd
    by_cases hx : x = v
    · subst hx
      have hMy : M (e φ).2 ((e φ).1 u) = 0 := eq_zero_of_deg_eq_zero M hM0 hd _
      rw [hMsym] at hMy
      dsimp [q']
      rw [hMy, zero_div, mul_zero]
    · have hd' : deg M ((e φ).1 ⟨x, hx⟩) = 0 := hd
      dsimp [q']
      rw [hsupp_deg _ ⟨x, hx⟩ hd', zero_mul]
  · intro x b
    rw [transport]
    simp only [e.apply_symm_apply]
    by_cases hx : x = v
    · subst x
      calc ∑ f : ↑(({v} : Set V)ᶜ) → Fin N, ∑ y : Fin N,
              q' (f, y) * b ((e.symm (f, y)) v)
          = ∑ f : ↑(({v} : Set V)ᶜ) → Fin N,
              p f * ((∑ y : Fin N, M (f u) y * b y) / deg M (f u)) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            have hval : ∀ y : Fin N, (e.symm (f, y)) v = y := fun y => dite_eq_left rfl
            simp_rw [hval, q', mul_assoc, ← Finset.mul_sum, div_mul_eq_mul_div, ← Finset.sum_div]
        _ = ∑ i : Fin N, law M i * ((∑ y : Fin N, M i y * b y) / deg M i) :=
            hM u (fun i => (∑ y : Fin N, M i y * b y) / deg M i)
        _ = ∑ i : Fin N, law M i * b i := weighted_stationary M hM0 hMsym b
    · let x' : ↑(({v} : Set V)ᶜ) := ⟨x, hx⟩
      calc ∑ f : ↑(({v} : Set V)ᶜ) → Fin N, ∑ y : Fin N,
              q' (f, y) * b ((e.symm (f, y)) x)
          = ∑ f : ↑(({v} : Set V)ᶜ) → Fin N, p f * b (f x') := by
            refine Finset.sum_congr rfl fun f _ => ?_
            have hval : ∀ y : Fin N, (e.symm (f, y)) x = f x' := fun _ => dite_eq_right hx
            simp_rw [hval, q']
            calc ∑ y : Fin N, p f * (M (f u) y / deg M (f u)) * b (f x')
                = p f * ((∑ y : Fin N, M (f u) y) / deg M (f u)) * b (f x') := by
                  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_div]
              _ = p f * b (f x') := by rw [hsum_trans f]
        _ = ∑ i : Fin N, law M i * b i := hM x' b
  · rw [transport]
    simp only [e.apply_symm_apply]
    have hterm : ∀ (f : ↑(({v} : Set V)ᶜ) → Fin N) (y : Fin N),
        q' (f, y) * Real.log (weight H M hMsym (e.symm (f, y)) / q' (f, y)) =
          (M (f u) y / deg M (f u)) *
            (p f * Real.log (weight J M hMsym f / p f) + p f * Real.log (deg M (f u))) := by
      intro f y
      rw [weight_leaf_eq H v u hu hun M hMsym f y]
      dsimp [q']
      by_cases hpf : p f = 0
      · simp [hpf]
      by_cases hMy : M (f u) y = 0
      · simp [hMy]
      have hwf : weight J M hMsym f ≠ 0 := fun h => hpf (hsupp_w f h)
      have hdeg : deg M (f u) ≠ 0 := fun h => hpf (hsupp_deg f u h)
      have hfrac : (weight J M hMsym f * M (f u) y) / (p f * (M (f u) y / deg M (f u))) =
          (weight J M hMsym f / p f) * deg M (f u) := by field_simp
      rw [hfrac, Real.log_mul (div_ne_zero hwf hpf) hdeg]
      ring
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div]
    have hcollapse : ∀ f : ↑(({v} : Set V)ᶜ) → Fin N,
        ((∑ y : Fin N, M (f u) y) / deg M (f u)) *
          (p f * Real.log (weight J M hMsym f / p f) + p f * Real.log (deg M (f u))) =
        p f * Real.log (weight J M hMsym f / p f) + p f * Real.log (deg M (f u)) := fun f => by
      change (deg M (f u) / deg M (f u)) * _ = _
      by_cases hd : deg M (f u) = 0
      · simp [hsupp_deg f u hd]
      · rw [div_self hd, one_mul]
    simp_rw [hcollapse]
    rw [Finset.sum_add_distrib, hE, hM u (fun i => Real.log (deg M i))]
    change _ + growth M = _
    have hc' : (Fintype.card ↑(({v} : Set V)ᶜ) : ℝ) + 1 = Fintype.card V := by exact_mod_cast hc
    rw [← hc']
    ring

private theorem law_tree {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) (hMsym : ∀ i j, M i j = M j i) (hm : 0 < mass M)
    {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (ht : T.IsTree) :
    HasWeightedLaw M hMsym T := by
  have := ht.nonempty
  cases subsingleton_or_nontrivial V with
  | inl hs => exact law_singleton M hM0 hMsym hm T
  | inr hn =>
    obtain ⟨v, u, hu, hun, ht', hc⟩ := treeRemoveLeaf ht
    exact law_attach M hM0 hMsym T v u hu hun hc (law_tree M hM0 hMsym hm _ ht')
termination_by Fintype.card V
decreasing_by omega

theorem weighted_tree_bound {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (ht : H.IsTree)
    (N : ℕ) (hN : 0 < N) (M : Matrix (Fin N) (Fin N) ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j) (_ : ∀ i j, M i j ≤ 1) (hMsym : ∀ i j, M i j = M j i) :
    ((∑ i : Fin N, ∑ j : Fin N, M i j) / (N : ℝ) ^ 2) ^ H.edgeFinset.card ≤
      (∑ φ : V → Fin N, ∏ e ∈ H.edgeFinset, evalEdgeM M hMsym φ e) /
        (N : ℝ) ^ Fintype.card V := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have := ht.nonempty
  cases subsingleton_or_nontrivial V with
  | inl hs =>
    have hedge : H.edgeFinset = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro ed hed
      induction ed using Sym2.ind with
      | _ a b => exact H.ne_of_adj (mem_edgeFinset.mp hed) (Subsingleton.elim a b)
    let : Unique V := ⟨⟨Classical.arbitrary V⟩, fun _ => Subsingleton.elim _ _⟩
    rw [hedge, card_empty, pow_zero, @Fintype.card_unique V, pow_one]
    simp only [prod_empty, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      @Fintype.card_unique V, pow_one, nsmul_eq_mul, mul_one, div_self hNpos.ne', le_refl]
  | inr hn =>
    have hv := ht.card_edgeFinset
    have he : 0 < H.edgeFinset.card := by
      have := Fintype.one_lt_card (α := V)
      omega
    change (mass M / (N : ℝ) ^ 2) ^ H.edgeFinset.card ≤
      (∑ φ : V → Fin N, weight H M hMsym φ) / (N : ℝ) ^ Fintype.card V
    by_cases h0 : mass M = 0
    · rw [h0, zero_div, zero_pow he.ne']
      exact div_nonneg (Finset.sum_nonneg fun φ _ => weight_nonneg H M hM0 hMsym φ) (by positivity)
    have hm : 0 < mass M :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => deg_nonneg M hM0 i) (Ne.symm h0)
    obtain ⟨p, hp, hsupp_w, _, hmarg, hent⟩ := law_tree M hM0 hMsym hm H ht
    have hp1 : ∑ φ : V → Fin N, p φ = 1 := by
      simpa [law_sum M hm] using hmarg (Classical.arbitrary V) (fun _ => 1)
    obtain ⟨hZpos, hgibbs⟩ := gibbs_le_log_sum p (weight H M hMsym) hp
      (weight_nonneg H M hM0 hMsym) hsupp_w hp1
    rw [hent] at hgibbs
    have hpi := (gibbs_le_log_sum (law M) (fun _ : Fin N => (1 : ℝ)) (law_nonneg M hM0 hm)
      (fun _ => zero_le_one) (fun _ h => by norm_num at h) (law_sum M hm)).2
    rw [law_entropy M hm] at hpi
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hpi
    set Z : ℝ := ∑ φ : V → Fin N, weight H M hMsym φ
    apply (Real.log_le_log_iff (pow_pos (div_pos hm (pow_pos hNpos 2)) _)
      (div_pos hZpos (pow_pos hNpos _))).mp
    simp only [Real.log_pow, Real.log_div hm.ne' (pow_ne_zero 2 hNpos.ne'),
      Real.log_div hZpos.ne' (pow_ne_zero _ hNpos.ne')]
    have hv' : (H.edgeFinset.card : ℝ) + 1 = Fintype.card V := by exact_mod_cast hv
    have he' : (1 : ℝ) ≤ H.edgeFinset.card := by exact_mod_cast he
    rw [← hv'] at hgibbs ⊢
    push_cast
    linarith only [hgibbs, mul_nonneg (sub_nonneg.mpr he') (sub_nonneg.mpr hpi)]

end TreeGraphon
