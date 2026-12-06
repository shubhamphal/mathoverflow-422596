module

public import Mathlib.Computability.Partrec
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace Mathoverflow422596

/-- Two-sided left shift `(shift x) i = x (i + 1)` on bi-infinite configurations `Int -> Bool`. -/
def shift (x : ℤ → Bool) : ℤ → Bool := fun i => x (i + 1)

/-- Integer iterate `(shiftInt k x) i = x (i + k)` of the two-sided shift on `Int -> Bool`. -/
def shiftInt (k : ℤ) (x : ℤ → Bool) : ℤ → Bool := fun i => x (i + k)

/-- A nonempty closed two-sided shift-invariant subset of `Int -> Bool`. -/
def IsSubshift (X : Set (ℤ → Bool)) : Prop :=
  IsClosed X ∧ X.Nonempty ∧ ∀ x : ℤ → Bool, x ∈ X ↔ shift x ∈ X

/-- The finite binary word `w` occurs in `x : Int -> Bool` starting at coordinate `j`. -/
def OccursAt (w : List Bool) (x : ℤ → Bool) (j : ℤ) : Prop :=
  ∀ i : Fin w.length, x (j + (i.1 : ℤ)) = w[i.1]'i.2

/-- Time-zero cylinder set `{x : Int -> Bool | OccursAt w x 0}` of a finite word `w`. -/
def cylinder (w : List Bool) : Set (ℤ → Bool) :=
  {x : ℤ → Bool | OccursAt w x 0}

/-- Language of all finite binary words occurring in points of `X subset Int -> Bool`. -/
def subshiftLanguage (X : Set (ℤ → Bool)) : Set (List Bool) :=
  {w : List Bool | ∃ x ∈ X, ∃ j : ℤ, OccursAt w x j}

/-- Slice `x[j .. j + q)` extracted as a `List Bool` of length `q`. -/
def extractWord (x : ℤ → Bool) (j : ℤ) (q : ℕ) : List Bool :=
  (List.range q).map (fun i : ℕ => x (j + (i : ℤ)))

/-- Word complexity `p_X(q)`: the number of distinct length-`q` words in `subshiftLanguage X`. -/
noncomputable def wordComplexity (X : Set (ℤ → Bool)) (q : ℕ) : ℕ :=
  Set.ncard {w : List Bool | w.length = q ∧ w ∈ subshiftLanguage X}

/-- A subshift `X` has zero topological entropy if `(log p_X(q)) / q -> 0` as `q -> infty`. -/
def HasZeroTopologicalEntropy (X : Set (ℤ → Bool)) : Prop :=
  Filter.Tendsto
    (fun q : ℕ => Real.log (wordComplexity X q : ℝ) / (q : ℝ))
    Filter.atTop (nhds 0)

/-- Topological minimality of a subshift `X`: `X` is a subshift and every `x in X` has dense
two-sided shift orbit in `X`. -/
def IsMinimalSubshift (X : Set (ℤ → Bool)) : Prop :=
  IsSubshift X ∧
    ∀ x ∈ X, ∀ U : Set (ℤ → Bool), IsOpen U → (X ∩ U).Nonempty →
      ∃ k : ℤ, shiftInt k x ∈ U

/-- Uniform syndeticity (bounded gaps) of every word of `subshiftLanguage X` across all points
of `X`. -/
def IsUniformlyRecurrentSubshift (X : Set (ℤ → Bool)) : Prop :=
  ∀ w ∈ subshiftLanguage X, ∃ G : ℕ, 0 < G ∧
    ∀ x ∈ X, ∀ j : ℤ, ∃ t : ℕ, t < G ∧ OccursAt w x (j + (t : ℤ))

/-- Topological strong mixing of the shift restricted to `X subset Int -> Bool`. -/
def IsTopologicallyMixing (X : Set (ℤ → Bool)) : Prop :=
  ∀ U V : Set (ℤ → Bool), IsOpen U → IsOpen V →
    (X ∩ U).Nonempty → (X ∩ V).Nonempty →
    ∃ T : ℕ, ∀ t ≥ T, (X ∩ U ∩ shift^[t] ⁻¹' V).Nonempty

/-- Topological weak mixing of the shift restricted to `X subset Int -> Bool` (transitivity of the
diagonal shift `shift x shift` on `X x X`). -/
def IsTopologicallyWeaklyMixing (X : Set (ℤ → Bool)) : Prop :=
  ∀ U₁ V₁ U₂ V₂ : Set (ℤ → Bool),
    IsOpen U₁ → IsOpen V₁ → IsOpen U₂ → IsOpen V₂ →
    (X ∩ U₁).Nonempty → (X ∩ V₁).Nonempty → (X ∩ U₂).Nonempty → (X ∩ V₂).Nonempty →
    ∃ t : ℕ, (X ∩ U₁ ∩ shift^[t] ⁻¹' V₁).Nonempty ∧ (X ∩ U₂ ∩ shift^[t] ⁻¹' V₂).Nonempty

/-- `mu` is a shift-invariant Borel probability measure on `Int -> Bool` concentrated on `X`. -/
def IsShiftInvariantProbOn (X : Set (ℤ → Bool))
    (μ : MeasureTheory.Measure (ℤ → Bool)) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧ μ X = 1 ∧
    MeasureTheory.MeasurePreserving shift μ μ

/-- Unique ergodicity of `(X, shift)` with unique shift-invariant Borel probability measure `mu`
concentrated on `X`. -/
def IsUniquelyErgodicSubshift (X : Set (ℤ → Bool))
    (μ : MeasureTheory.Measure (ℤ → Bool)) : Prop :=
  IsShiftInvariantProbOn X μ ∧
    ∀ ν : MeasureTheory.Measure (ℤ → Bool), IsShiftInvariantProbOn X ν → ν = μ

/-- Strict ergodicity: simultaneous topological minimality and unique ergodicity. -/
def IsStrictlyErgodicSubshift (X : Set (ℤ → Bool))
    (μ : MeasureTheory.Measure (ℤ → Bool)) : Prop :=
  IsMinimalSubshift X ∧ IsUniquelyErgodicSubshift X μ

/-- Measure-theoretic ergodicity of a transformation `f` with respect to `mu`. -/
def IsErgodicFor {α : Type*} [MeasurableSpace α] (f : α → α)
    (μ : MeasureTheory.Measure α) : Prop :=
  MeasureTheory.MeasurePreserving f μ μ ∧
    ∀ E : Set α, MeasurableSet E → f ⁻¹' E = E → μ E = 0 ∨ μ Eᶜ = 0

/-- Total ergodicity of `(Int -> Bool, shift, mu)`: every positive iterate `shift^[k]` (`k >= 1`) is
ergodic. -/
def IsTotallyErgodicMeasure (μ : MeasureTheory.Measure (ℤ → Bool)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → IsErgodicFor (shift^[k]) μ

/-- Measure-theoretic weak mixing of `(Int -> Bool, shift, mu)` via Cesaro decay of absolute
correlations. -/
def IsWeaklyMixingMeasure (μ : MeasureTheory.Measure (ℤ → Bool)) : Prop :=
  ∀ A B : Set (ℤ → Bool), MeasurableSet A → MeasurableSet B →
    Filter.Tendsto
      (fun N : ℕ =>
        ((N : ℝ)⁻¹) * ∑ t ∈ Finset.range N,
          |(μ (A ∩ shift^[t] ⁻¹' B)).toReal - (μ A).toReal * (μ B).toReal|)
      Filter.atTop (nhds 0)

/-- Measure-theoretic strong mixing of `(Int -> Bool, shift, mu)`: for all measurable sets `A, B`,
`mu(A inter shift^{-t} B) -> mu(A) * mu(B)` as `t -> infty`. -/
def IsStronglyMixingMeasure (μ : MeasureTheory.Measure (ℤ → Bool)) : Prop :=
  ∀ A B : Set (ℤ → Bool), MeasurableSet A → MeasurableSet B →
    Filter.Tendsto
      (fun t : ℕ => μ (A ∩ shift^[t] ⁻¹' B))
      Filter.atTop (nhds (μ A * μ B))

/-- Parameter schedule `P = (m, r, a)` of a dual-block minimal elevated staircase: spacer stage
`m n`, staircase cut count `r n`, and spacer repetition scale `a n`. -/
structure StaircaseSchedule where
  /-- Earlier block index `m n` supplying the stage-`n` dual spacer blocks. -/
  m : ℕ → ℕ
  /-- Number `r n` of staircase spacer insertions at stage `n` (`r n + 1` copies of `B_n`). -/
  r : ℕ → ℕ
  /-- Base repetition parameter `a n` controlling the stage-`n` spacer elevation. -/
  a : ℕ → ℕ

/-- `k`-fold concatenation `w ++ w ++ ... ++ w` of a finite word `w`. -/
def repeatWord {α : Type*} (k : ℕ) (w : List α) : List α :=
  (List.replicate k w).flatten

/-- Single-transition dual-block spacer `u^{2 a - j} ++ v^{a + j}` of exact length
`a (3 |u| + 1) + j` whenever `|v| = |u| + 1` and `j <= 2 a`. -/
def makeSpacer (u v : List Bool) (a j : ℕ) : List Bool :=
  repeatWord (2 * a - j) u ++ repeatWord (a + j) v

/-- Single recursion step assembling `(B_{n+1}, B'_{n+1})` from `B_n`, `(B_{m_n}, B'_{m_n})`,
cut count `r`, and repetition parameter `a`:
`B_{n+1} = (prod_{j=0}^{r-1} (B_n ++ S_j)) ++ B_n` and `B'_{n+1}` replaces only `S_0` by `S_1`. -/
def assembleDualStep (bn bm bpm : List Bool) (r a : ℕ) : List Bool × List Bool :=
  let tail :=
    ((List.range (r - 1)).map (fun i => bn ++ makeSpacer bm bpm a (i + 1))).flatten ++ bn
  (bn ++ makeSpacer bm bpm a 0 ++ tail, bn ++ makeSpacer bm bpm a 1 ++ tail)

/-- Finite history `[(B_0, B'_0), ..., (B_n, B'_n)]` of a dual-block minimal elevated staircase,
starting from `B_0 = [false]` (length `1`) and `B'_0 = [false, true]` (length `2`). -/
def dualBlockHistory (P : StaircaseSchedule) : ℕ → List (List Bool × List Bool)
  | 0 => [([false], [false, true])]
  | n + 1 =>
      let hist := dualBlockHistory P n
      let cur := hist.getD n ([false], [false, true])
      let sp := hist.getD (P.m n) ([false], [false, true])
      hist ++ [assembleDualStep cur.1 sp.1 sp.2 (P.r n) (P.a n)]

/-- Coupled stage-`n` block pair `(B_n, B'_n)` of lengths `h_n` and `h_n + 1`. -/
def dualBlockPair (P : StaircaseSchedule) (n : ℕ) : List Bool × List Bool :=
  (dualBlockHistory P n).getD n ([false], [false, true])

/-- Primary stage-`n` block `B_n` of length `h_n`. -/
def dualBlockA (P : StaircaseSchedule) (n : ℕ) : List Bool :=
  (dualBlockPair P n).1

/-- Companion stage-`n` block `B'_n` of length `h_n + 1`. -/
def dualBlockB (P : StaircaseSchedule) (n : ℕ) : List Bool :=
  (dualBlockPair P n).2

/-- Stage-`n`, subcolumn-`j` spacer `S_{n, j} = B_{m_n}^{2 a_n - j} ++ (B'_{m_n})^{a_n + j}`. -/
def spacerWord (P : StaircaseSchedule) (n j : ℕ) : List Bool :=
  makeSpacer (dualBlockA P (P.m n)) (dualBlockB P (P.m n)) (P.a n) j

/-- Primary block length `h_n = |B_n|`. -/
def blockLen (P : StaircaseSchedule) (n : ℕ) : ℕ :=
  (dualBlockA P n).length

/-- Base elevation length `C_n = a_n * (3 * h_{m_n} + 1)` so `|S_{n, j}| = C_n + j`. -/
def elevOffset (P : StaircaseSchedule) (n : ℕ) : ℕ :=
  P.a n * (3 * blockLen P (P.m n) + 1)

/-- Half-spacer run floor `Q_n = a_n * h_{m_n}` bounding both homogeneous halves of `S_{n, j}`. -/
def spacerFloor (P : StaircaseSchedule) (n : ℕ) : ℕ :=
  P.a n * blockLen P (P.m n)

/-- Admissibility conditions guaranteeing strict ergodicity, topological strong mixing, and
measure-theoretic strong mixing of `dualBlockSubshift P`. -/
structure AdmissibleSchedule (P : StaircaseSchedule) : Prop where
  /-- Spacer stage never exceeds current stage. -/
  m_le : ∀ n : ℕ, P.m n ≤ n
  /-- Spacer stages diverge to infinity (forcing topological minimality and strict ergodicity). -/
  m_tendsto : Filter.Tendsto P.m Filter.atTop Filter.atTop
  /-- At least two staircase spacers are inserted at every stage. -/
  two_le_r : ∀ n : ℕ, 2 ≤ P.r n
  /-- Cut counts diverge to infinity. -/
  r_tendsto : Filter.Tendsto P.r Filter.atTop Filter.atTop
  /-- Repetition parameter dominates cut count so every `2 a_n - j > a_n` for `j < r_n`. -/
  r_le_a : ∀ n : ℕ, P.r n ≤ P.a n
  /-- Finite-measure summability of relative spacer growth `(C_n + r_n) / h_n`. -/
  spacer_summable :
    Summable (fun n : ℕ => ((elevOffset P n + P.r n : ℕ) : ℝ) / (blockLen P n : ℝ))
  /-- Quadratic staircase flatness `r_n^2 / h_n -> 0` for elevated-staircase strong mixing. -/
  r_sq_div_tendsto :
    Filter.Tendsto
      (fun n : ℕ => ((P.r n : ℕ) : ℝ) ^ 2 / (blockLen P n : ℝ))
      Filter.atTop (nhds 0)

/-- The dual-block minimal elevated staircase subshift: all `x : Int -> Bool` whose every finite
contiguous word is an infix of some primary block `dualBlockA P n`. -/
def dualBlockSubshift (P : StaircaseSchedule) : Set (ℤ → Bool) :=
  {x : ℤ → Bool | ∀ (j : ℤ) (q : ℕ), ∃ n : ℕ, extractWord x j q <:+: dualBlockA P n}

/-- Pure-integer binary bit length `floor(log_2 n) + 1` (with `bitLen 0 = 0`). -/
def bitLen (n : ℕ) : ℕ :=
  ((List.range n).filter (fun k => Nat.ble (2 ^ k) n)).length

/-- Iterated-logarithmic integer weight `phi(n) = bitLen(n + 4) * bitLen(bitLen(n + 4) + 4)^2`
with `sum 1 / ((n + 2) * phi(n)) < infty` and `phi(n) = Theta((log n) * (log log n)^2)`. -/
def iterLogWeight (n : ℕ) : ℕ :=
  let l := bitLen (n + 4)
  l * (bitLen (l + 4)) ^ 2

/-- Explicit pure-integer length-and-repetition history for `canonicalSchedule`. -/
def canonicalLenHistory : ℕ → List (ℕ × ℕ)
  | 0 =>
      let r0 := 32 * 3 * iterLogWeight 1
      [(1, r0)]
  | n + 1 =>
      let prev := canonicalLenHistory n
      let cur := prev.getD n (1, 2)
      let hn := cur.1
      let an := cur.2
      let rn := 32 * (n + 3) * iterLogWeight (n + 1)
      let dn := (prev.getD (n / 2) (1, 2)).1
      let hn1 := (rn + 1) * hn + rn * (an * (3 * dn + 1)) + rn * (rn - 1) / 2
      let dn1 :=
        if (n + 1) / 2 = n + 1 then hn1 else (prev.getD ((n + 1) / 2) (1, 2)).1
      let den1 := 2 * (n + 3) * iterLogWeight (n + 1)
      let rn1 := 32 * (n + 4) * iterLogWeight (n + 2)
      let an1 := max rn1 (hn1 / (den1 * (3 * dn1 + 1)))
      prev ++ [(hn1, an1)]

/-- Single explicit parameter-free computable schedule achieving sub-summable near-linear word
complexity `O(q * log q * (log (log (log q)))^2)`. -/
def canonicalSchedule : StaircaseSchedule where
  m n := n / 2
  r n := 32 * (n + 3) * iterLogWeight (n + 1)
  a n := ((canonicalLenHistory n).getD n (1, 2)).2

/-- The explicit parameter-free minimal, uniquely ergodic, topologically and measure-theoretically
strongly mixing, zero-entropy, computably decidable binary subshift `X_*`. -/
def canonicalSubshift : Set (ℤ → Bool) :=
  dualBlockSubshift canonicalSchedule

/-- Computable Boolean test for whether `w` is a contiguous infix of `u`. -/
def listInfixBool (w u : List Bool) : Bool :=
  (List.range (u.length + 1)).any (fun i => (u.drop i).take w.length == w)

/-- Explicit decision procedure for membership in `subshiftLanguage canonicalSubshift`. -/
def canonicalDecide (w : List Bool) : Bool :=
  listInfixBool w (dualBlockA canonicalSchedule (2 * w.length + 7))

private abbrev zS := StaircaseSchedule
private abbrev zA := AdmissibleSchedule
private abbrev zi {α : Type*} [MeasurableSpace α] := @MeasurableSet α _
private alias zk := Classical.choose_spec
private abbrev zl {α : Type*} [SemilatticeSup α] [Nonempty α] {p : α → Prop} :=
 @Filter.eventually_atTop α _ _ p
private alias zm := Filter.Eventually.of_forall
private abbrev zn := @MeasureTheory.Integrable
private abbrev zo := @MeasureTheory.MeasurePreserving
private abbrev zw := @Finset.mem_Ico
private alias zz := Nat.cast_nonneg
private alias Z0 := Nat.sub_add_cancel
private alias Z1 := Nat.mul_le_mul_left
private alias Z2 := Nat.mul_le_mul_right
private abbrev Z3 := @Set.indicator_of_mem
private abbrev Z4 := @Set.indicator_of_notMem
private abbrev Z5 := Real.dist_eq
private abbrev Z6 := @List.length_append
private abbrev Z8 := @Finset.mem_range
private alias Za := Finset.sum_congr
private alias Zb := Finset.sum_le_sum
private alias Zc := Finset.sum_nonneg
private alias Zd := Finset.card_le_card
private alias Ze := MeasureTheory.integral_nonneg
private alias Zf := MeasureTheory.integral_mono
private alias Zg := MeasureTheory.measureReal_def
private alias Zh := MeasureTheory.measureReal_nonneg
private alias Zi := MeasureTheory.measure_mono
private alias Zj := MeasureTheory.measureReal_mono
private alias Zl := MeasureTheory.integrable_const
private alias Zm := Function.iterate_succ_apply'
private alias Zn := div_le_div_of_nonneg_right
private alias Zo := mul_le_mul_of_nonneg_left
private alias Zp := mul_le_mul_of_nonneg_right
private alias Zq := strictMono_nat_of_lt_succ
private alias Zs := Nat.cast_le
private alias Zw := Nat.div_le_self
private abbrev ZA := @List.length_drop
private abbrev ZC := @List.append_assoc
private abbrev ZD := @List.getElem?_append_left
private abbrev ZE := @List.getElem?_append_right
private alias ZH := Finset.mem_union_left
private alias ZI := Finset.mem_union_right
private abbrev ZJ := @Finset.mem_filter
private abbrev ZK := @Finset.mem_coe
private abbrev ZL := @Finset.sum_range_succ
private abbrev ZM := @Finset.card_range
private abbrev ZN := @Set.mem_iUnion
private alias ZP := le_trans
private alias ZQ := lt_of_lt_of_le
private alias ZR := lt_of_le_of_lt
private alias ZS := le_max_left
private alias ZT := le_max_right
private alias ZU := Filter.eventually_ge_atTop
private abbrev ZV := @MeasureTheory.Measure
private alias ZW := MeasureTheory.measure_ne_top
private alias ZY := MeasureTheory.Measure.restrict_apply'
private alias ZZ := MeasureTheory.Measure.restrict_apply
private alias z0 := Primrec.const
private abbrev z6 := @Finset.mem_singleton
private abbrev z8 := @Finset.sum_add_distrib
private alias zb := Finset.single_le_sum
private alias zd := Nat.mul_le_mul
private abbrev ze := Nat.lt_succ_self
private alias zf := Nat.succ_le_of_lt
private alias zh := ENNReal.toReal_ofReal
private alias z1 := MeasureTheory.integral_congr_ae
private alias z_ := MeasureTheory.integral_sub
private alias zD := Metric.tendsto_atTop
private alias zE := abs_of_nonneg
private abbrev zF := @div_le_iff₀
private abbrev zG := @le_div_iff₀
private abbrev zH := @Finset.sum_sub_distrib
private abbrev zK := @List.getD_eq_getElem?_getD
private abbrev zL := @List.getElem?_eq_getElem
private alias zM := Nat.exists_eq_succ_of_ne_zero
private abbrev zp := @div_le_div_iff₀
private abbrev zs := @div_mul_cancel₀
private alias zu := add_le_add_right
private alias zv := add_le_add
private abbrev z4 := @Set.mem_preimage
private alias z5 := Set.inter_subset_left
private alias Z9 := Set.inter_subset_right
private alias Y0 := MeasureTheory.integrable_finsetSum
private alias Y1 := MeasureTheory.integral_finsetSum
private alias Y2 := MeasureTheory.integral_const_mul
private alias Y3 := MeasureTheory.integral_indicator_const
private alias Y4 := MeasureTheory.measure_union_le
private alias Y6 := MeasureTheory.measure_biUnion_finset_le
private alias Y7 := MeasureTheory.measureReal_union_le
private alias Y8 := MeasureTheory.measureReal_biUnion_finset_le
private alias Y9 := MeasureTheory.measureReal_union
private alias Ya := AdmissibleSchedule.two_le_r
private alias Yb := AdmissibleSchedule.r_le_a
private alias Yd := AdmissibleSchedule.r_sq_div_tendsto
private alias Ye := AdmissibleSchedule.r_tendsto
private alias Yf := AdmissibleSchedule.m_tendsto
private alias Yg := AdmissibleSchedule.spacer_summable
private alias Yh := Nat.add_sub_cancel
private alias Yi := Nat.add_sub_cancel_left
private alias Ym := Nat.add_le_add_right
private abbrev Yp := Nat.div_add_mod
private alias Yq := Nat.pos_of_ne_zero
private alias Ys := Nat.succ_lt_succ
private abbrev Yt := Nat.sub_le
private abbrev Yu := Nat.le_succ
private alias Yv := Nat.mul_pos
private alias Yw := Nat.add_pos_left
private alias Yy := Nat.pow_le_pow_right
private alias Yz := Nat.one_le_pow
private alias YD := Nat.le_ceil
private alias YF := Nat.find_spec
private alias YG := Nat.find_min
private abbrev YH := @List.mem_range
private abbrev YI := @List.mem_map
private abbrev YO := @List.take_append_of_le_length
private abbrev YP := @List.drop_append_of_le_length
private alias YQ := mul_nonneg
private alias YR := div_nonneg
private alias YS := inv_nonneg
private alias YT := le_of_lt
private alias YU := ne_of_gt
private alias YV := half_pos
private alias YW := squeeze_zero
private alias YX := Summable.of_nonneg_of_le
private abbrev X0 := @Finset.mem_Icc
private alias X1 := Set.disjoint_left
private alias X2 := Finset.disjoint_left
private abbrev X8 := @Finset.sum_union
private alias X9 := Iio_mem_nhds
private abbrev Xb := Primrec.nat_add
private abbrev Xc := Primrec.nat_mul
private abbrev Xd := Primrec.nat_sub
private alias Xe := Primrec.pair
private alias Xf := MeasurableSet.iUnion
private alias Xg := MeasurableSet.iInter
private alias Xh := measurableSet_Ico
private abbrev Xi := HasZeroTopologicalEntropy
private abbrev Xj := IsShiftInvariantProbOn
private abbrev Xl := IsMinimalSubshift
private abbrev Xp := dualBlockSubshift
private noncomputable abbrev Xq := wordComplexity
private alias Xo := Filter.tendsto_atTop_atTop
private alias Xs := Filter.tendsto_add_atTop_nat
private alias Xu := MeasureTheory.setIntegral_const
private alias Xv := ENNReal.ofReal_pos
private alias Xx := ENNReal.ofReal_ne_top
private alias Xy := Real.log_pos
private alias Xz := Real.log_le_log
private alias XB := MeasureTheory.Measure.map_apply
private alias XC := MeasureTheory.ae_iff
private alias XD := Function.iterate_mul
private abbrev XG := @Finset.mem_image
private abbrev XH := @Finset.mem_biUnion
private abbrev XI := @Finset.mem_product
private abbrev XK := @Finset.sum_image
private alias XN := Finset.card_image_le
private alias XO := Finset.card_union_le
private abbrev XR := @Set.mem_inter_iff
private abbrev XV := @Set.mem_iInter
private abbrev XW := @Set.mem_singleton_iff
private abbrev XX := @Set.PairwiseDisjoint
private abbrev XY := @MeasureTheory.IsProbabilityMeasure
private abbrev XZ := @MeasureTheory.AEStronglyMeasurable
private alias W1 := MeasureTheory.measure_sdiff_null
private alias W2 := MeasureTheory.measure_mono_null
private alias W5 := MeasureTheory.norm_integral_le_integral_norm
private alias W8 := div_le_div_of_nonneg_left
private alias W9 := one_div_le_one_div_of_le
private alias Wh := measurableSet_singleton
private alias Wj := continuous_apply
private alias Wk := isOpen_discrete
private abbrev Wo := @div_lt_iff₀
private alias Wr := Real.rpow_pos_of_pos
private abbrev Wt := Real.exp_pos
private abbrev Wv := Real.sqrt_nonneg
private alias Ww := Real.sqrt_pos
private alias Wy := Real.sqrt_le_sqrt
private alias Wz := not_lt_of_ge
private alias WB := le_antisymm
private alias WC := lt_trichotomy
private alias WG := abs_nonneg
private alias WH := abs_mul
private alias WI := abs_div
private abbrev WL := @pow_le_pow_right₀
private alias WM := mul_pos
private alias WR := one_div_pos
private alias WS := squeeze_zero'
private alias WT := squeeze_zero_norm'
private alias WV := summable_geometric_of_lt_one
private alias WW := tendsto_pow_atTop_nhds_zero_of_lt_one
private alias WX := ENNReal.toReal_mul
private alias WY := ENNReal.ofReal_mul
private alias WZ := ENNReal.mul_ne_top
private alias V7 := Nat.mul_div_le
private alias V9 := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
private abbrev Vd := @List.getElem_append_left
private abbrev Ve := @List.getElem_append_right
private abbrev Vf := @List.take_append_drop
private alias Vg := Nat.mod_lt
private alias Vi := Nat.lt_succ_iff
section
open MeasureTheory Filter Finset Set Real Function ENNReal
private lemma qw (t : ℕ) (x : ℤ → Bool) (i : ℤ) : shift^[t] x i = x (i + (t : ℤ)) := by
 induction t generalizing x i with
 | zero=>simp
 | succ t ih =>
  simp only[iterate_succ_apply,ih,shift];congr 1;omega
private lemma qbI (x : ℤ → Bool) : shiftInt 0 x = x := by ext i;simp[shiftInt]
private lemma yl (a b : ℤ) (x : ℤ → Bool) : shiftInt (a + b) x = shiftInt a (shiftInt b x) := by
 ext i;simp only[shiftInt];congr 1;omega
private lemma qG (t : ℕ) (x : ℤ → Bool) : shiftInt (t : ℤ) x = shift^[t] x := by
 ext i;rw[qw]
 rfl
private lemma qap : Continuous shift :=continuous_pi (fun i=>Wj (i+1))
private lemma qP (k : ℤ) : Continuous (shiftInt k) :=continuous_pi (fun i=>Wj (i+k))
private lemma yC : Measurable shift :=qap.measurable
private lemma yD {X : Set (ℤ → Bool)} (hX : IsSubshift X)
 (k : ℤ) {x : ℤ → Bool} (hx : x ∈ X) : shiftInt k x ∈ X := by
 induction k using Int.induction_on with
 | zero=>simpa[qbI] using hx
 | succ n ih =>
  have Y:shiftInt ((n:ℤ)+1) x=shift (shiftInt (n:ℤ) x):=by
   ext i;simp only[shiftInt,shift];congr 1;omega
  rw[Y];exact(hX.2.2 _).mp ih
 | pred n ih =>
  have Y:shift (shiftInt (-(n:ℤ)-1) x)=shiftInt (-(n:ℤ)) x:=by
   ext i;simp only[shiftInt,shift];congr 1;omega
  exact(hX.2.2 _).mpr (Y.symm▸ih)
private instance qcU (w : List Bool) (x : ℤ → Bool) (j : ℤ) : Decidable (OccursAt w x j) := by
 unfold OccursAt;infer_instance
private instance qdF (w : List Bool) (x : ℤ → Bool) : Decidable (x ∈ cylinder w) := by
 unfold cylinder;exact qcU w x 0
private lemma qe (x : ℤ → Bool) (j : ℤ) (q : ℕ) : (extractWord x j q).length = q := by
 simp[extractWord]
private lemma qx (x : ℤ → Bool) (j : ℤ) (q i : ℕ) (Y : i < q) :
 (extractWord x j q)[i]'(by rw [qe]; exact Y) = x (j + (i : ℤ)) := by
 have hm:extractWord x j q=List.map (fun t:ℕ=>x (j+(t:ℤ))) (List.range q):=rfl
 have h:(extractWord x j q)[i]? = some (x (j+(i:ℤ))):=by
  rw[hm,List.getElem?_map,List.getElem?_range Y,Option.map_some]
 exact Option.some.inj ((zL _).symm.trans h)
private lemma qk (w : List Bool) (x : ℤ → Bool) (j : ℤ) :
 OccursAt w x j ↔ extractWord x j w.length = w := by
 constructor
 · intro h;refine List.ext_getElem (qe x j w.length) (fun i _ Y=>?_)
   rw[qx x j w.length i Y];exact h ⟨i,Y⟩
 · intro h ⟨i,hi⟩;have h1:=congrArg (fun l=>l[i]?) h
   rw[List.getElem?_eq_getElem (by rw[qe];exact hi),qx x j w.length i hi,zL hi,
    Option.some.injEq] at h1
   exact h1
private lemma qbj (w : List Bool) (x : ℤ → Bool) (j k : ℤ) :
 OccursAt w (shiftInt k x) j ↔ OccursAt w x (j + k) := by
 simp only[OccursAt,shiftInt];refine⟨fun h i=>?_,fun h i=>?_⟩
 · convert h i using 2;omega
 · convert h i using 2;omega
private lemma qa7 (w : List Bool) (j : ℤ) : IsOpen {x : ℤ → Bool | OccursAt w x j} := by
 have Y:{x:ℤ → Bool | OccursAt w x j} =
  ⋂ i:Fin w.length,(fun x:ℤ → Bool=>x (j+(i.1:ℤ))) ⁻¹' ({w[i.1]}:Set Bool):=by
  ext x;simp[OccursAt]
 rw[Y];exact isOpen_iInter_of_finite (fun i =>(Wk ({w[i.1]}:Set Bool)).preimage (Wj (j+(i.1:ℤ))))
private lemma qbQ (w : List Bool) : IsOpen (cylinder w) :=qa7 w 0
private lemma yq (w : List Bool) (j : ℤ) : zi {x : ℤ → Bool | OccursAt w x j} :=
 (qa7 w j).measurableSet
private lemma q5 (w : List Bool) : zi (cylinder w) :=(qbQ w).measurableSet
private lemma qc3 {x : ℤ → Bool} {U : Set (ℤ → Bool)} (hU : IsOpen U) (hx : x ∈ U) : ∃ N : ℕ,
  {y : ℤ → Bool | OccursAt (extractWord x (-(N : ℤ)) (2 * N + 1)) y (-(N : ℤ))} ⊆ U := by
 rw[isOpen_pi_iff] at hU;obtain⟨I,u,hu,ef⟩:=hU x hx;obtain⟨N,hN⟩:∃ N:ℕ,∀ i∈I,|i| ≤ (N:ℤ):=by
  refine⟨I.sup (fun i=>i.natAbs),fun i hi=>?_⟩
  have eg:(i.natAbs:ℤ)≤((I.sup (fun j=>j.natAbs):ℕ):ℤ) :=Int.ofNat_le.mpr (Finset.le_sup hi)
  rwa[Int.natCast_natAbs] at eg
 refine⟨N,fun y hy=>ef fun i hi=>?_⟩
 have h1:=abs_le.mp (hN i hi);set Y:ℕ:=(i+(N:ℤ)).toNat;have ec:Y<2*N+1:=by omega
 have ee:(extractWord x (-(N:ℤ)) (2*N+1)).length=2*N+1 :=qe _ _ _;have ed:=hy ⟨Y,ee.symm▸ec⟩
 rw[qx _ _ _ Y ec] at ed;have eb : -(N:ℤ)+(Y:ℤ)=i:=by omega
 rw[eb] at ed;rw[ed];exact(hu i hi).2
private lemma qax {X : Set (ℤ → Bool)} (Y : IsSubshift X) (w : List Bool) :
 w ∈ subshiftLanguage X ↔ (X ∩ cylinder w).Nonempty := by
 constructor
 · rintro⟨x,hx,j,hj⟩;refine⟨shiftInt j x,yD Y j hx,?_⟩
   change OccursAt w (shiftInt j x) 0;rwa[qbj,zero_add]
 · rintro⟨x,hx,hx0⟩;exact⟨x,hx,0,hx0⟩
private lemma yI (q : ℕ) : {w : List Bool | w.length = q}.Finite := by
 induction q with
 | zero =>
  have :{w:List Bool | w.length=0}={[]}:=by ext w;simp
  rw[this];exact finite_singleton []
 | succ q ih =>
  have Y:{w:List Bool | w.length=q+1}=((fun w=>false :: w) '' {w:List Bool | w.length=q}) ∪
   ((fun w=>true :: w) '' {w:List Bool | w.length=q}):=by
   ext w;constructor
   · intro hw
     cases w with
     | nil=>simp at hw
     | cons b ws =>
      cases b
      · left;exact⟨ws,by simpa using hw,rfl⟩
      · right;exact⟨ws,by simpa using hw,rfl⟩
   · rintro (⟨ws,hws,rfl⟩ | ⟨ws,hws,rfl⟩) <;> simpa using hws
  rw[Y];exact(ih.image _).union (ih.image _)
private lemma y7 {X : Set (ℤ → Bool)} (hX : X.Nonempty) (q : ℕ) : 1 ≤ Xq X q := by
 obtain⟨x,hx⟩:=hX
 have Y:extractWord x 0 q∈{w:List Bool | w.length=q∧w∈subshiftLanguage X} :=⟨qe x 0 q,x,hx,0,
   (qk _ x 0).mpr (by rw[qe])⟩
 have eb:{w:List Bool | w.length=q∧w∈subshiftLanguage X}.Finite :=(yI q).subset (fun _ hw=>hw.1)
 exact zf ((ncard_pos eb).mpr ⟨_,Y⟩)
private lemma qcV (q : ℕ) : ncard {w : List Bool | w.length = q} = 2 ^ q := by
 induction q with
 | zero =>
  have h0:{w:List Bool | w.length=0}={[]}:=by ext w;simp
  rw[h0];simp
 | succ q ih =>
  set S:={w:List Bool | w.length=q};have Y:S.Finite:=yI q
  have ec:{w:List Bool | w.length=q+1}=((fun w=>false :: w) '' S)∪((fun w=>true :: w) '' S):=by
   ext w
   cases w with
   | nil=>simp
   | cons b ws=>cases b <;> simp[S]
  have eb:Disjoint ((fun w=>false :: w) '' S) ((fun w=>true :: w) '' S) :=
   X1.mpr (by rintro _ ⟨_,_,rfl⟩ ⟨_,_,h⟩;cases h)
  rw[ec,ncard_union_eq eb (Y.image _) (Y.image _),ncard_image_of_injective S List.cons_injective,
   ncard_image_of_injective S List.cons_injective,ih,pow_succ]
  ring
private lemma qcg (X : Set (ℤ → Bool)) (q : ℕ) : Xq X q ≤ 2 ^ q :=
 (ncard_le_ncard (fun _ hw=>hw.1) (yI q)).trans (le_of_eq (qcV q))
private lemma qg {w u : List Bool} :
 w <:+: u ↔ ∃ i : ℕ, i + w.length ≤ u.length ∧ (u.drop i).take w.length = w := by
 constructor
 · rintro⟨s,t,rfl⟩;refine⟨s.length,by simp,?_⟩
   rw[List.append_assoc,List.drop_left,List.take_left]
 · rintro⟨i,_,hw⟩;refine⟨u.take i,u.drop (i+w.length),?_⟩
   have h1:w++u.drop (i+w.length)=u.drop i:=by
    have Y:=Vf w.length (u.drop i);rwa[hw,List.drop_drop] at Y
   rw[List.append_assoc,h1,List.take_append_drop]
private lemma qt {α : Type*} (k : ℕ) (w : List α) : (repeatWord k w).length = k * w.length := by
 simp[repeatWord]
private lemma yh {α : Type*} (k : ℕ) (w : List α) : repeatWord (k + 1) w = w ++ repeatWord k w := by
 simp[repeatWord,List.replicate_succ]
private lemma qaF {α : Type*} (k : ℕ) (w : List α) :
 repeatWord (k + 1) w = repeatWord k w ++ w := by
 induction k with
 | zero=>simp[repeatWord]
 | succ k ih =>
  conv_lhs=>rw[yh,ih]
  rw[←List.append_assoc,←yh]
private lemma qbk {u v : List Bool} (Y : v.length = u.length + 1) {a j : ℕ} (hj : j ≤ 2 * a) :
 (makeSpacer u v a j).length = a * (3 * u.length + 1) + j := by
 simp only[makeSpacer,List.length_append,qt,Y];zify [hj];ring
private lemma qbe (P : zS) (n : ℕ) : (dualBlockHistory P n).length = n + 1 := by
 induction n with
 | zero=>rfl
 | succ n ih=>simp[dualBlockHistory,ih]
private lemma qcm (P : zS) {k n : ℕ} (ec : k ≤ n) :
 (dualBlockHistory P n).getD k ([false], [false, true]) = dualBlockPair P k := by
 induction n with
 | zero =>
  obtain rfl:k=0:=by omega
  rfl
 | succ n ih =>
  rcases eq_or_lt_of_le ec with rfl | ed
  · rfl
  · have eb:k≤n:=by omega
    have Y:k<(dualBlockHistory P n).length:=by rw[qbe];omega
    simp only[dualBlockHistory,List.getD_eq_getElem?_getD,ZD Y];exact ih eb
private lemma qdz (P : zS) : dualBlockA P 0 = [false] := rfl
private lemma qdA (P : zS) : dualBlockB P 0 = [false, true] := rfl
private lemma yi (P : zS) : blockLen P 0 = 1 := rfl
private lemma yT (P : zS) {n : ℕ} (hm : P.m n ≤ n) : dualBlockPair P (n + 1) =
  assembleDualStep (dualBlockA P n) (dualBlockA P (P.m n))
   (dualBlockB P (P.m n)) (P.r n) (P.a n) := by
 have Y:(dualBlockHistory P n).length=n+1:=qbe P n
 have h1:(dualBlockHistory P n).getD n ([false],[false,true])=dualBlockPair P n:=rfl
 have h2:(dualBlockHistory P n).getD (P.m n) ([false],[false,true]) =
  dualBlockPair P (P.m n):=qcm P hm
 unfold dualBlockPair
 conv_lhs=>rw[dualBlockHistory]
 rw[h1,h2,List.getD_eq_getElem?_getD,ZE (by rw[Y]),Y,Nat.sub_self,
  List.getElem?_cons_zero,Option.getD_some]
 rfl
private lemma yy (P : zS) {n : ℕ} (hm : P.m n ≤ n) (hr : 1 ≤ P.r n) : dualBlockA P (n + 1) =
  ((List.range (P.r n)).map (fun j => dualBlockA P n ++ spacerWord P n j)).flatten ++
   dualBlockA P n := by
 have hp:=congrArg Prod.fst (yT P hm);simp only[dualBlockA] at hp ⊢;rw[hp]
 simp only[assembleDualStep,spacerWord];obtain⟨r',Y⟩:=zM (by omega:P.r n≠0)
 rw[Y,Nat.succ_sub_one,List.range_succ_eq_map,List.map_cons,List.flatten_cons,List.map_map]
 simp only[Function.comp_def,List.append_assoc,Nat.succ_eq_add_one,dualBlockA]
private lemma qa8 (P : zS) {n : ℕ} (hm : P.m n ≤ n) : dualBlockB P (n + 1) =
  dualBlockA P n ++ spacerWord P n 1 ++ (((List.range (P.r n - 1)).map
    (fun i => dualBlockA P n ++ spacerWord P n (i + 1))).flatten ++
    dualBlockA P n) := by
 have Y:=congrArg Prod.snd (yT P hm);simpa[dualBlockB,assembleDualStep,spacerWord] using Y
private lemma qE (P : zS)
 (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k) (n : ℕ) :
 (dualBlockB P n).length = blockLen P n + 1 := by
 induction n using Nat.strong_induction_on with
 | h n ih =>
  cases n with
  | zero=>rfl
  | succ n =>
   have Y:P.m n≤n:=hm n
   have eb:(dualBlockB P (P.m n)).length=blockLen P (P.m n)+1 :=ih (P.m n) (Nat.lt_succ_of_le Y)
   have ed:=hr n;have ec:=ha n;have h0:(spacerWord P n 0).length=elevOffset P n :=qbk eb (by omega)
   have h1:(spacerWord P n 1).length=elevOffset P n+1 :=qbk eb (by omega)
   have hp:=yT P Y;have hA:blockLen P (n+1)=(dualBlockPair P (n+1)).1.length:=rfl
   have hB:(dualBlockB P (n+1)).length=(dualBlockPair P (n+1)).2.length:=rfl;rw[hA,hB,hp]
   simp only[assembleDualStep,List.length_append]
   change (dualBlockA P n).length+(spacerWord P n 1).length+_ =
    ((dualBlockA P n).length+(spacerWord P n 0).length+_)+1
   rw[h0,h1];omega
private lemma qag (P : zS) (hm : ∀ k, P.m k ≤ k) (Y : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k)
 (n : ℕ) {j : ℕ} (hj : j ≤ 2 * P.a n) :
 (spacerWord P n j).length = elevOffset P n + j :=
 qbk (qE P hm Y ha (P.m n)) hj
private lemma qbR (r : ℕ) : ∑ j ∈ range r, j = r * (r - 1) / 2 := by
 induction r with
 | zero=>simp
 | succ r ih =>
  rw[ZL,ih,Yh];rcases r with _ | r
  · simp
  · have Y:2∣(r+1)*r:=by
     rcases Nat.even_or_odd r with ⟨k,rfl⟩ | ⟨k,rfl⟩
     · exact⟨k*(2*k+1),by ring⟩
     · exact⟨(k+1)*(2*k+1),by ring⟩
    obtain⟨m,hm⟩:=Y;have h2:(r+1+1)*(r+1)=2*(m+(r+1)):=by linarith
    rw[Nat.add_sub_cancel,h2,hm,Nat.mul_div_cancel_left _ (by omega),
     Nat.mul_div_cancel_left _ (by omega)]
private lemma qb8 (r c : ℕ) :
 ((List.range r).map (fun j => c + j)).sum = r * c + r * (r - 1) / 2 := by
 have h:((List.range r).map (fun j=>c+j)).sum = ∑ j∈range r,(c+j):=by
  induction r with
  | zero=>simp
  | succ r ih =>
   rw[List.range_succ,List.map_append,List.sum_append,ih,ZL]
   simp
 rw[h,Finset.sum_add_distrib,sum_const,Finset.card_range,smul_eq_mul,qbR]
private lemma q9 (P : zS)
 (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k) (n : ℕ) :
 blockLen P (n + 1) =
  (P.r n + 1) * blockLen P n + P.r n * elevOffset P n + P.r n * (P.r n - 1) / 2 := by
 have ed:=hr n;have ec:=ha n;have hA:=yy P (hm n) (by omega)
 unfold blockLen;rw[hA,List.length_append,List.length_flatten,List.map_map]
 have Y:List.map ((List.length) ∘ fun j=>dualBlockA P n++spacerWord P n j)
  (List.range (P.r n)) =
  (List.range (P.r n)).map (fun j=>(blockLen P n+elevOffset P n)+j):=by
  refine List.map_congr_left (fun j hj=>?_)
  have eb:j<P.r n:=YH.mp hj
  simp only[Function.comp_def,List.length_append,qag P hm hr ha n (by omega:j≤2*P.a n)]
  unfold blockLen;omega
 rw[Y,qb8];unfold blockLen;ring
private lemma qi (P : zS)
 (hm : ∀ k, P.m k ≤ k) (Y : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k) (n : ℕ) :
 0 < blockLen P n := by
 induction n with
 | zero=>simp[yi]
 | succ n ih =>
  rw[q9 P hm Y ha n];exact Yw (Yw (Yv (Nat.succ_pos _) ih) _) _
private lemma qp (P : zS) (hm : ∀ k, P.m k ≤ k) (Y : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k) :
 StrictMono (blockLen P) := by
 refine Zq (fun n=>?_)
 rw[q9 P hm Y ha n];have eb:=qi P hm Y ha n
 have ec:2*blockLen P n≤(P.r n+1)*blockLen P n :=Z2 _ (by have :=Y n;omega)
 omega
private lemma qcI (P : zS) (hm : ∀ k, P.m k ≤ k) (n : ℕ) :
 dualBlockA P n <+: dualBlockA P (n + 1) := by
 have Y:=congrArg Prod.fst (yT P (hm n));change dualBlockA P n <+: (dualBlockPair P (n+1)).1;rw[Y]
 simp only[assembleDualStep,List.append_assoc];exact⟨_,rfl⟩
private lemma qcJ (P : zS) (hm : ∀ k, P.m k ≤ k) (Y : ∀ k, 2 ≤ P.r k) (n : ℕ) :
 dualBlockA P n <:+ dualBlockA P (n + 1) := by
 rw[yy P (hm n) (by have :=Y n;omega)]
 exact⟨_,rfl⟩
private lemma yZ (P : zS) (hm : ∀ k, P.m k ≤ k) {k n : ℕ} (Y : k ≤ n) :
 dualBlockA P k <+: dualBlockA P n := by
 induction n with
 | zero=>cases Nat.eq_zero_of_le_zero Y;exact List.prefix_rfl
 | succ n ih =>
  rcases eq_or_lt_of_le Y with rfl | eb
  · exact List.prefix_rfl
  · exact(ih (by omega)).trans (qcI P hm n)
private lemma qcw (P : zS) (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) {k n : ℕ} (Y : k ≤ n) :
 dualBlockA P k <:+ dualBlockA P n := by
 induction n with
 | zero=>cases Nat.eq_zero_of_le_zero Y;exact List.suffix_rfl
 | succ n ih =>
  rcases eq_or_lt_of_le Y with rfl | eb
  · exact List.suffix_rfl
  · exact(ih (by omega)).trans (qcJ P hm hr n)
private lemma yr (P : zS) (hm : ∀ k, P.m k ≤ k) {k n : ℕ} (Y : k ≤ n) :
 dualBlockA P k <:+: dualBlockA P n :=
 (yZ P hm Y).isInfix
private lemma qb4 (P : zS) (hm : ∀ k, P.m k ≤ k) {k n : ℕ} (eb : k < n) :
 dualBlockA P k <:+: dualBlockB P n := by
 obtain⟨Y,rfl⟩:=zM (by omega:n≠0)
 have h1:dualBlockA P Y <+: dualBlockB P (Y+1):=by rw[qa8 P (hm Y),List.append_assoc];exact⟨_,rfl⟩
 exact((yZ P hm (by omega)).trans h1).isInfix
private lemma qcW (P : zS) (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k)
 {n : ℕ} (hn : 1 ≤ n) (b : Bool) :
 [b] <:+: dualBlockA P n := by
 suffices h1:[b] <:+: dualBlockA P 1 from h1.trans (yr P hm hn)
 have eb:P.m 0=0:=Nat.eq_zero_of_le_zero (hm 0);have ee:2≤P.a 0:=ZP (hr 0) (ha 0)
 have ed:[false,true] <:+: spacerWord P 0 0:=by
  simp only[spacerWord,eb,makeSpacer,qdz,qdA,Nat.add_zero];obtain⟨a',ec⟩:=zM (by omega:P.a 0≠0)
  rw[ec,yh]
  exact⟨repeatWord (2*(a'+1)-0) [false],repeatWord a' [false,true],by simp[List.append_assoc]⟩
 have Y:spacerWord P 0 0 <:+: dualBlockA P 1:=by
  have hp:=congrArg Prod.fst (yT P (hm 0));change spacerWord P 0 0 <:+: (dualBlockPair P 1).1
  rw[hp];simp only[assembleDualStep,spacerWord];exact⟨dualBlockA P 0,_,rfl⟩
 have hb:[b] <:+: [false,true]:=by
  cases b
  · exact⟨[],[true],rfl⟩
  · exact⟨[false],[],rfl⟩
 exact(hb.trans ed).trans Y
private lemma qbK (P : zS) (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (n : ℕ) :
 ∃ (u v : List Bool),blockLen P n ≤ u.length ∧ blockLen P n ≤ v.length ∧
  dualBlockA P (n + 1) = u ++ dualBlockA P n ++ v := by
 have ec:=hr n;have hA:=yy P (hm n) (by omega)
 obtain⟨r',eb⟩:=zM (by omega:P.r n-1≠0)
 have Y:P.r n=r'+2:=by omega
 rw[Y,List.range_succ_eq_map,List.map_cons,List.flatten_cons,
  List.range_succ_eq_map,List.map_cons,List.map_cons,List.flatten_cons] at hA
 refine⟨dualBlockA P n++spacerWord P n 0,spacerWord P n 1 ++
   ((List.map ((fun j=>dualBlockA P n++spacerWord P n j) ∘ Nat.succ ∘ Nat.succ)
    (List.range r')).flatten++dualBlockA P n),?_,?_,?_⟩
 · simp only[blockLen,List.length_append];omega
 · simp only[blockLen,List.length_append];omega
 · rw[hA];simp[List.append_assoc]
private lemma yz (P : zS) (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k)
 (w : List Bool) (eb : ℕ) (hw : w <:+: dualBlockA P eb) :
 ∃ x ∈ Xp P, OccursAt w x 0 := by
 obtain⟨ek,ez,ei⟩:=hw
 have eC: ∀ k:ℕ,∃ p:List Bool × List Bool,
  blockLen P (eb+k)≤p.1.length∧blockLen P (eb+k)≤p.2.length ∧
  dualBlockA P (eb+k+1)=p.1++dualBlockA P (eb+k)++p.2:=by
  intro k;obtain⟨u,v,hu,hv,ew⟩:=qbK P hm hr (eb+k);exact⟨(u,v),hu,hv,ew⟩
 choose uv eB eE es using eC
 let Y:ℕ → ℕ:=Nat.rec ek.length (fun k acc=>(uv k).1.length+acc)
 have ed:Y 0=ek.length:=rfl;have ec: ∀ k,Y (k+1)=(uv k).1.length+Y k:=fun _=>rfl
 let er:ℕ → (ℤ → Bool):=fun k i =>
  let eK:ℤ:=i+Int.ofNat (Y k)
  if 0≤eK then (dualBlockA P (eb+k)).getD eK.toNat false else false
 have ef: ∀ k,k≤Y k:=by
  intro k
  induction k with
  | zero=>omega
  | succ k ih =>
   have hp:=qi P hm hr ha (eb+k);have hl:=eB k;rw[ec];omega
 have ee: ∀ k,Y k+w.length+k≤blockLen P (eb+k):=by
  intro k
  induction k with
  | zero =>
   have h0:=congrArg List.length ei;simp only[List.length_append] at h0
   rw[ed,Nat.add_zero,Nat.add_zero];unfold blockLen;omega
  | succ k ih =>
   have ew:=congrArg List.length (es k);simp only[List.length_append] at ew
   have hp:=qi P hm hr ha (eb+k);have eT:=eE k;rw[ec,show eb+(k+1)=eb+k+1 from by omega]
   unfold blockLen at ih ⊢;omega
 have ej: ∀{k m:ℕ},k≤m → Y k≤Y m:=by
  intro k m et
  induction m with
  | zero=>cases Nat.eq_zero_of_le_zero et;exact le_rfl
  | succ m ih =>
   rcases eq_or_lt_of_le et with rfl | ey
   · exact le_rfl
   · have :=ih (by omega);rw[ec];omega
 have eo: ∀{k m:ℕ},k≤m → blockLen P (eb+k)+(Y m-Y k)≤blockLen P (eb+m):=by
  intro k m et
  induction m with
  | zero=>cases Nat.eq_zero_of_le_zero et;simp
  | succ m ih =>
   rcases eq_or_lt_of_le et with rfl | ey
   · simp
   · have el:k≤m:=by omega
     have hprev:=ih el;have eP:=ej el;have ew:=congrArg List.length (es m)
     simp only[List.length_append] at ew;rw[ec,show eb+(m+1)=eb+m+1 from by omega]
     unfold blockLen at hprev ⊢;omega
 have en: ∀(a b c:List Bool) (t:ℕ),t<b.length → (a++b++c).getD (a.length+t) false=b.getD t false:=by
  intro a b c t ht;rw[List.append_assoc,List.getD_eq_getElem?_getD,ZE (by omega),Yi,ZD ht,←zK]
 have ev: ∀ k (i:ℤ), -Int.ofNat (Y k)≤ i → i+Int.ofNat (Y k)<(blockLen P (eb+k):ℤ) →
  er (k+1) i=er k i:=by
  intro k i eA hhi;set t:ℕ:=(i+Int.ofNat (Y k)).toNat
  have ht:t<(dualBlockA P (eb+k)).length:=by unfold blockLen at hhi;omega
  have eH:Int.ofNat (Y (k+1))=((uv k).1.length:ℤ)+Int.ofNat (Y k):=by
   simp only[Int.ofNat_eq_natCast,ec,Nat.cast_add]
  have eO:i+Int.ofNat (Y (k+1))=((uv k).1.length+t:ℕ):=by rw[eH];push_cast;omega
  have eI:0≤ i+Int.ofNat (Y (k+1)):=by omega
  have eJ:0≤ i+Int.ofNat (Y k):=by omega
  dsimp only[er]
  change (if 0≤ i+Int.ofNat (Y (k+1)) then _ else _)=(if 0≤ i+Int.ofNat (Y k) then _ else _)
  rw[if_pos eI,if_pos eJ];have eL:(i+Int.ofNat (Y (k+1))).toNat=(uv k).1.length+t:=by omega
  rw[eL,show eb+(k+1)=eb+k+1 from by omega,es k]
  exact en _ _ _ t ht
 have eg: ∀(k m:ℕ) (i:ℤ),k≤m → -Int.ofNat (Y k)≤ i → i+Int.ofNat (Y k)<(blockLen P (eb+k):ℤ) →
  er m i=er k i:=by
  intro k m i et eA hhi
  induction m with
  | zero=>cases Nat.eq_zero_of_le_zero et;rfl
  | succ m ihm =>
   rcases eq_or_lt_of_le et with rfl | ey
   · rfl
   · have el:k≤m:=by omega
     have eP:=ej el;have eR:=eo el;simp only[Int.ofNat_eq_natCast] at eA hhi
     rw[ev m i (by simp only[Int.ofNat_eq_natCast];omega)
      (by simp only[Int.ofNat_eq_natCast];omega),ihm el]
 let x:ℤ → Bool:=fun i=>er (2*i.natAbs+1) i
 have ex: ∀(k:ℕ) (i:ℤ), -(k:ℤ)≤ i → i<(k:ℤ)+(w.length:ℤ) → x i=er k i:=by
  intro k i eA hhi;have h1:=ef k;have h2:=ee k;set eu:=2*i.natAbs+1;have eS:=ef eu;have eQ:=ee eu
  rcases le_total k eu with el | el
  · exact eg k eu i el (by simp only[Int.ofNat_eq_natCast];omega)
     (by simp only[Int.ofNat_eq_natCast];omega)
  · exact(eg eu k i el (by simp only[Int.ofNat_eq_natCast];omega)
     (by simp only[Int.ofNat_eq_natCast];omega)).symm
 refine⟨x,?_,?_⟩
 · intro j q;set k:ℕ:=j.natAbs+q+1;refine⟨eb+k,?_⟩
   rw[qg];have h1:=ef k;have h2:=ee k;set eh:ℕ:=(j+Int.ofNat (Y k)).toNat
   have eN:(eh:ℤ)=j+(Y k:ℤ):=by dsimp only[eh];simp only[Int.ofNat_eq_natCast];omega
   have eG:(((dualBlockA P (eb+k)).drop eh).take q).length=q:=by
    rw[List.length_take,List.length_drop];unfold blockLen at h2;omega
   refine⟨eh,by rw[qe];unfold blockLen at h2;omega,?_⟩
   refine List.ext_getElem (by rw[qe,eG]) (fun t _ eM=>?_)
   rw[qe] at eM
   rw[List.getElem_take,List.getElem_drop,qx x j q t eM,ex k (j+(t:ℤ)) (by omega) (by omega)]
   dsimp only[er];have eF:0≤j+(t:ℤ)+Int.ofNat (Y k):=by simp only[Int.ofNat_eq_natCast];omega
   change _=(if 0≤j+(t:ℤ)+Int.ofNat (Y k) then _ else _);rw[if_pos eF]
   have eD:(j+(t:ℤ)+Int.ofNat (Y k)).toNat=eh+t:=by simp only[Int.ofNat_eq_natCast];omega
   have ey:eh+t<(dualBlockA P (eb+k)).length:=by unfold blockLen at h2;omega
   rw[eD,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ey,Option.getD_some]
 · intro ⟨t,ht⟩;rw[zero_add,ex 0 (t:ℤ) (by omega) (by omega)]
   dsimp only[er];have eF:0≤(t:ℤ)+Int.ofNat (Y 0):=by simp only[Int.ofNat_eq_natCast,ed];omega
   change (if 0≤(t:ℤ)+Int.ofNat (Y 0) then _ else _)=_;rw[if_pos eF]
   have eD:((t:ℤ)+Int.ofNat (Y 0)).toNat=ek.length+t:=by simp only[Int.ofNat_eq_natCast,ed];omega
   rw[eD,Nat.add_zero,←ei,en ek w ez t ht,zK,zL ht,Option.getD_some]
private lemma qL (P : zS) (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k) :
 IsSubshift (Xp P) := by
 refine⟨?_,?_,?_⟩
 · rw[isClosed_iff_nhds];intro x hx j q;set N:ℕ:=j.natAbs+q
   let U:Set (ℤ → Bool) :={y | OccursAt (extractWord x (-(N:ℤ)) (2*N+1)) y (-(N:ℤ))}
   have eb:IsOpen U:=qa7 _ _;have ei:x∈U:=(qk _ x _).mpr (by rw[qe])
   obtain⟨y,eg,ej⟩:=hx U (eb.mem_nhds ei);have eh:extractWord x j q=extractWord y j q:=by
    refine List.ext_getElem (by simp[qe]) (fun t ek ee=>?_)
    rw[qe] at ee;rw[qx x j q t ee,qx y j q t ee];set ec:ℕ:=(j+(t:ℤ)+(N:ℤ)).toNat
    have ed:ec<2*N+1:=by omega
    have ef:=qe x (-(N:ℤ)) (2*N+1);have h:=eg ⟨ec,ef.symm▸ed⟩;rw[qx _ _ _ ec ed] at h
    have hc : -(N:ℤ)+(ec:ℤ)=j+(t:ℤ):=by omega
    rw[hc] at h;exact h.symm
   rw[eh];exact ej j q
 · obtain⟨x,hx,_⟩:=yz P hm hr ha [false] 0 List.infix_rfl;exact⟨x,hx⟩
 · intro x;have Y: ∀(j:ℤ) (q:ℕ),extractWord (shift x) j q=extractWord x (j+1) q:=by
    intro j q;simp only[extractWord,shift];refine List.map_congr_left (fun t _=>?_)
    congr 1;omega
   constructor
   · intro hx j q;rw[Y];exact hx (j+1) q
   · intro hx j q;have :=hx (j-1) q;rw[Y,sub_add_cancel] at this;exact this
private lemma yA (P : zS)
 (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k) (w : List Bool) :
 w ∈ subshiftLanguage (Xp P) ↔ ∃ n : ℕ, w <:+: dualBlockA P n := by
 constructor
 · rintro⟨x,hx,j,hj⟩;rw[qk] at hj;rw[←hj];exact hx j w.length
 · rintro⟨n,hn⟩;obtain⟨x,hx,Y⟩:=yz P hm hr ha w n hn;exact⟨x,hx,0,Y⟩
private def ya (F : Set (List Bool)) (W : List Bool) : Prop :=
 ∃ L:List (List Bool),(∀ u∈L,u∈F)∧L.flatten=W
private lemma qah {F : Set (List Bool)} {u : List Bool} (Y : u ∈ F) : ya F u :=
 ⟨[u],by simp[Y],by simp⟩
private lemma qci (F : Set (List Bool)) : ya F [] :=⟨[],by simp,rfl⟩
private lemma q6 {F : Set (List Bool)} {u v : List Bool} (hu : ya F u) (hv : ya F v) :
 ya F (u ++ v) := by
 obtain⟨ec,Y,rfl⟩:=hu;obtain⟨ed,eb,rfl⟩:=hv;refine⟨ec++ed,?_,List.flatten_append⟩
 intro w hw;rcases List.mem_append.mp hw with h | h
 · exact Y w h
 · exact eb w h
private lemma qa3 {F : Set (List Bool)} {u : List Bool} (Y : ya F u) (k : ℕ) :
 ya F (repeatWord k u) := by
 induction k with
 | zero=>exact qci F
 | succ k ih=>rw[yh];exact q6 Y ih
private lemma qbC {F : Set (List Bool)} {L : List (List Bool)} (Y : ∀ u ∈ L, ya F u) :
 ya F L.flatten := by
 induction L with
 | nil=>exact qci F
 | cons u us ih =>
  rw[List.flatten_cons]
  exact q6 (Y u List.mem_cons_self) (ih (fun v hv=>Y v (List.mem_cons_of_mem u hv)))
private def qai (P : zS) (m₀ N₀ : ℕ) : Set (List Bool) :=
 {u:List Bool | ∃ k:ℕ,m₀≤k∧k≤N₀∧(u=dualBlockA P k∨u=dualBlockB P k)}
private lemma qaq (P : zS) (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k)
 {m₀ N₀ : ℕ} (eb : m₀ ≤ N₀) (ed : ∀ k ≥ N₀, m₀ ≤ P.m k) :
 ∀ N ≥ N₀,ya (qai P m₀ N₀) (dualBlockA P N) ∧ ya (qai P m₀ N₀) (dualBlockB P N) := by
 intro N hN
 induction N using Nat.strong_induction_on with
 | h N ih =>
  rcases eq_or_lt_of_le hN with rfl | eg
  · exact⟨qah ⟨N₀,eb,le_rfl,Or.inl rfl⟩,qah ⟨N₀,eb,le_rfl,Or.inr rfl⟩⟩
  · obtain⟨n,rfl⟩:=zM (by omega:N≠0)
    have hn:N₀≤n:=by omega
    have ec:ya (qai P m₀ N₀) (dualBlockA P n) :=(ih n (ze n) hn).1
    have Y :
     ya (qai P m₀ N₀) (dualBlockA P (P.m n)) ∧
     ya (qai P m₀ N₀) (dualBlockB P (P.m n)):=by
     by_cases ef:P.m n≤N₀
     · exact⟨qah ⟨P.m n,ed n hn,ef,Or.inl rfl⟩,qah ⟨P.m n,ed n hn,ef,Or.inr rfl⟩⟩
     · exact ih (P.m n) (Nat.lt_succ_of_le (hm n)) (by omega)
    have ee: ∀ j:ℕ,ya (qai P m₀ N₀) (spacerWord P n j):=fun j =>q6 (qa3 Y.1 _) (qa3 Y.2 _)
    constructor
    · rw[yy P (hm n) (by have :=hr n;omega)]
      refine q6 (qbC ?_) ec
      intro u hu;obtain⟨j,_,rfl⟩:=YI.mp hu;exact q6 ec (ee j)
    · rw[qa8 P (hm n)];refine q6 (q6 ec (ee 1)) (q6 (qbC ?_) ec)
      intro u hu;obtain⟨i,_,rfl⟩:=YI.mp hu;exact q6 ec (ee (i+1))
private lemma qbz {L : List (List Bool)} {H : ℕ}
 (eb : ∀ u ∈ L, 0 < u.length) (Y : ∀ u ∈ L, u.length ≤ H)
 {s Q : ℕ} (hH : 1 ≤ H) (hQ : 2 * H ≤ Q) (hs : s + Q ≤ L.flatten.length) :
 ∃ (u : List Bool) (d : ℕ), u ∈ L ∧ d + u.length ≤ Q ∧
  (L.flatten.drop (s + d)).take u.length = u := by
 induction L generalizing s with
 | nil=>simp at hs;omega
 | cons u us ih =>
  simp only[List.flatten_cons,List.length_append] at hs;have ec:0<u.length:=eb u List.mem_cons_self
  have ee:u.length≤H:=Y u List.mem_cons_self;by_cases h0:s=0
  · subst h0;refine⟨u,0,List.mem_cons_self,by omega,?_⟩
    simp
  · by_cases eh:s<u.length
    · cases us with
      | nil=>simp at hs;omega
      | cons v vs =>
       have eg:v.length≤H:=Y v (List.mem_cons_of_mem u List.mem_cons_self)
       refine⟨v,u.length-s,List.mem_cons_of_mem u List.mem_cons_self,by omega,?_⟩
       have ef:s+(u.length-s)=u.length:=by omega
       rw[List.flatten_cons,List.flatten_cons,ef,List.drop_left,List.take_left]
    · obtain⟨v,d,hv,hd,ed⟩:=ih
       (fun w hw=>eb w (List.mem_cons_of_mem u hw))
       (fun w hw=>Y w (List.mem_cons_of_mem u hw))
       (s:=s-u.length) (by omega)
      refine⟨v,d,List.mem_cons_of_mem u hv,hd,?_⟩
      rw[List.flatten_cons,List.drop_append,List.drop_eq_nil_of_le (by omega),
       List.nil_append,show s+d-u.length=s-u.length+d from by omega]
      exact ed
private lemma yV {P : zS} (Y : zA P) : IsUniformlyRecurrentSubshift (Xp P) := by
 intro w hw;rw[yA P Y.m_le (Ya Y) (Yb Y)] at hw;obtain⟨ed,ec⟩:=hw;have ee:=qp P Y.m_le (Ya Y) (Yb Y)
 obtain⟨ei,en⟩:=(Xo.mp (Yf Y)) (ed+1);set eg:ℕ:=max (ed+1) ei;set H:ℕ:=blockLen P eg+1
 have hH:1≤H:=by omega
 have el: ∀ k≥eg,ed+1≤P.m k:=fun k hk=>en k (ZP (ZT _ _) hk)
 refine⟨2*H,by omega,fun x hx j=>?_⟩
 obtain⟨ev,ek⟩:=hx j (2*H);set N:ℕ:=max eg ev
 have ej:extractWord x j (2*H) <:+: dualBlockA P N :=ek.trans (yr P Y.m_le (ZT _ _))
 obtain⟨L,hL,eo⟩ :=(qaq P Y.m_le (Ya Y) (ZS (ed+1) ei) el N (ZS _ _)).1;rw[←eo,qg,qe] at ej
 obtain⟨s,hs,eb⟩:=ej;have ew: ∀ u∈L,0<u.length:=by
  intro u hu;obtain⟨k,_,_,rfl | rfl⟩:=hL u hu
  · exact qi P Y.m_le (Ya Y) (Yb Y) k
  · rw[qE P Y.m_le (Ya Y) (Yb Y) k];omega
 have es: ∀ u∈L,u.length≤H:=by
  intro u hu;obtain⟨k,_,eu,rfl | rfl⟩:=hL u hu
  · exact Nat.le_succ_of_le (ee.monotone eu)
  · rw[qE P Y.m_le (Ya Y) (Yb Y) k];exact Nat.succ_le_succ (ee.monotone eu)
 obtain⟨u,d,eA,eD,eh⟩ :=qbz ew es hH le_rfl hs;have ex:w <:+: u:=by
  obtain⟨k,eE,_,rfl | rfl⟩:=hL u eA
  · exact ec.trans (yr P Y.m_le (by omega))
  · exact ec.trans (qb4 P Y.m_le (by omega))
 rw[qg] at ex;obtain⟨e,eF,ef⟩:=ex;have eB:1≤w.length∨w.length=0:=by omega
 rcases eq_or_ne w [] with rfl | ey
 · exact⟨0,by omega,fun i=>Fin.elim0 i⟩
 have eC:1≤w.length:=List.length_pos_iff.mpr ey;refine⟨d+e,by omega,?_⟩
 rw[qk]
 have ez:extractWord x (j+((d+e:ℕ):ℤ)) w.length =
  ((extractWord x j (2*H)).drop (d+e)).take w.length:=by
  have er:(((extractWord x j (2*H)).drop (d+e)).take w.length).length=w.length:=by
   rw[List.length_take,List.length_drop,qe];omega
  refine List.ext_getElem (by rw[qe,er]) (fun i et _=>?_)
  rw[qe] at et;rw[qx _ _ _ i et,List.getElem_take,List.getElem_drop,qx _ _ _ (d+e+i) (by omega)]
  congr 1;omega
 rw[ez,←eb]
 have h1:(((L.flatten.drop s).take (2*H)).drop (d+e)).take w.length =
  (L.flatten.drop (s+d+e)).take w.length:=by
  rw[List.drop_take,List.take_take,Nat.min_eq_left (by omega),List.drop_drop,Nat.add_assoc]
 have h2:((((L.flatten.drop (s+d)).take u.length).drop e).take w.length) =
  (L.flatten.drop (s+d+e)).take w.length:=by
  rw[List.drop_take,List.take_take,Nat.min_eq_left (by omega),List.drop_drop]
 rw[h1,←h2,eh,ef]
private lemma qaN {X : Set (ℤ → Bool)} (hX : IsSubshift X) (Y : IsUniformlyRecurrentSubshift X) :
 Xl X := by
 refine⟨hX,fun x hx U hU ⟨y,hyX,hyU⟩=>?_⟩
 obtain⟨N,eb⟩:=qc3 hU hyU;set w:=extractWord y (-(N:ℤ)) (2*N+1)
 have hw:w∈subshiftLanguage X :=⟨y,hyX, -(N:ℤ),(qk w y (-(N:ℤ))).mpr (by simp[w,qe])⟩
 obtain⟨G,_,hG⟩:=Y w hw;obtain⟨t,_,ht⟩:=hG x hx 0;rw[zero_add] at ht;refine⟨(t:ℤ)+(N:ℤ),eb ?_⟩
 change OccursAt w (shiftInt ((t:ℤ)+(N:ℤ)) x) (-(N:ℤ));rw[qbj];convert ht using 2
 omega
private lemma qa4 {P : zS} (Y : zA P) : Xl (Xp P) :=qaN (qL P Y.m_le (Ya Y) (Yb Y)) (yV Y)
private def qj (w W : List Bool) : ℕ :=if w.length=0 then W.length
 else ((List.range (W.length+1-w.length)).filter (fun i=>(W.drop i).take w.length == w)).length
private lemma yf (w W : List Bool) : qj w W ≤ W.length := by
 unfold qj;split_ifs with h0
 · exact le_rfl
 · calc ((List.range (W.length+1-w.length)).filter _).length
     ≤ (List.range (W.length+1-w.length)).length:=List.length_filter_le _ _
    _ = W.length+1-w.length:=List.length_range
    _ ≤ W.length:=by omega
private lemma qaU {p : ℕ → Bool} (a b : ℕ) : ((List.range (a + b)).filter p).length =
  ((List.range a).filter p).length + ((List.range b).filter (fun i => p (a + i))).length := by
 rw[List.range_add,List.filter_append,List.length_append,List.filter_map,List.length_map]
 rfl
private lemma qR (w u v : List Bool) : qj w u + qj w v ≤ qj w (u ++ v) ∧
  qj w (u ++ v) ≤ qj w u + qj w v + w.length := by
 unfold qj;split_ifs with h0
 · simp[h0]
 · set ℓ:=w.length;have hℓ : 1 ≤ ℓ:=by omega
   by_cases hu : ℓ ≤ u.length
   · by_cases hv : ℓ ≤ v.length
     · set a:=u.length+1 - ℓ;set ec:=ℓ - 1;set b:=v.length+1 - ℓ
       have eb:(u++v).length+1 - ℓ = a+ec+b:=by rw[List.length_append];omega
       rw[eb,qaU (a+ec) b,qaU a ec]
       have ed:((List.range a).filter (fun i=>((u++v).drop i).take ℓ == w)).length =
        ((List.range a).filter (fun i=>(u.drop i).take ℓ == w)).length:=by
        congr 1;refine List.filter_congr (fun i hi=>?_)
        have eg:i<a:=YH.mp hi
        rw[List.drop_append_of_le_length (by omega),YO (by rw[List.length_drop];omega)]
       have Y:((List.range b).filter (fun i=>((u++v).drop (a+ec+i)).take ℓ == w)).length =
        ((List.range b).filter (fun i=>(v.drop i).take ℓ == w)).length:=by
        congr 1;refine List.filter_congr (fun i _=>?_)
        have ej:a+ec+i=u.length+i:=by omega
        rw[ej,List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,Yi]
       have ek:((List.range ec).filter (fun i=>((u++v).drop (a+i)).take ℓ == w)).length≤ec :=
        (List.length_filter_le _ _).trans (by rw[List.length_range])
       rw[ed,Y];omega
     · have ef:v.length+1 - ℓ = 0:=by omega
       set a:=u.length+1 - ℓ;set ee:=v.length
       have eb:(u++v).length+1 - ℓ = a+ee:=by rw[List.length_append];omega
       rw[ef,List.range_zero,List.filter_nil,List.length_nil,eb,qaU a ee]
       have ed:((List.range a).filter (fun i=>((u++v).drop i).take ℓ == w)).length =
        ((List.range a).filter (fun i=>(u.drop i).take ℓ == w)).length:=by
        congr 1;refine List.filter_congr (fun i hi=>?_)
        have eg:i<a:=YH.mp hi
        rw[List.drop_append_of_le_length (by omega),YO (by rw[List.length_drop];omega)]
       have eh:((List.range ee).filter (fun i=>((u++v).drop (a+i)).take ℓ == w)).length≤ee :=
        (List.length_filter_le _ _).trans (by rw[List.length_range])
       rw[ed];omega
   · have ei:u.length+1 - ℓ = 0:=by omega
     rw[ei,List.range_zero,List.filter_nil,List.length_nil,zero_add];by_cases hv : ℓ ≤ v.length
     · set b:=v.length+1 - ℓ
       have eb:(u++v).length+1 - ℓ = u.length+b:=by rw[List.length_append];omega
       rw[eb,qaU u.length b]
       have Y:((List.range b).filter (fun i=>((u++v).drop (u.length+i)).take ℓ == w)).length =
        ((List.range b).filter (fun i=>(v.drop i).take ℓ == w)).length:=by
        congr 1;refine List.filter_congr (fun i _=>?_)
        rw[List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append,Yi]
       have eh:((List.range u.length).filter
        (fun i=>((u++v).drop i).take ℓ == w)).length≤u.length :=
        (List.length_filter_le _ _).trans (by rw[List.length_range])
       rw[Y];omega
     · have ef:v.length+1 - ℓ = 0:=by omega
       rw[ef,List.range_zero,List.filter_nil,List.length_nil,zero_add];refine⟨Nat.zero_le _,?_⟩
       calc
        ((List.range ((u++v).length+1 - ℓ)).filter _).length
          ≤ (u++v).length+1 - ℓ :=(List.length_filter_le _ _).trans (by rw[List.length_range])
        _ ≤ ℓ:=by rw[List.length_append];dsimp only[ℓ] at hu hv ⊢;omega
private lemma qbf (w : List Bool) (L : List (List Bool)) : (L.map (qj w)).sum ≤ qj w L.flatten ∧
  qj w L.flatten ≤ (L.map (qj w)).sum + L.length * w.length := by
 induction L with
 | nil =>
  simp only[List.map_nil,List.sum_nil,List.flatten_nil,List.length_nil,zero_mul,add_zero,
   qj,zero_le,true_and]
  split_ifs with h0
  · exact le_rfl
  · have :1-w.length=0:=by omega
    simp[this]
 | cons u us ih =>
  simp only[List.map_cons,List.sum_cons,List.flatten_cons,List.length_cons]
  have Y:=qR w u us.flatten;constructor
  · omega
  · have :(us.length+1)*w.length=us.length*w.length+w.length:=by ring
    omega
private noncomputable def yU (w W : List Bool) : ℝ :=(qj w W:ℝ)/(W.length:ℝ)
private lemma qcx {P : zS} (hP : zA P) (w : List Bool) (n : ℕ) :
 |yU w (dualBlockA P (n + 1)) - yU w (dualBlockA P n)| ≤
  2 * (((elevOffset P n + P.r n : ℕ) : ℝ) / (blockLen P n : ℝ)) +
   3 * ((w.length : ℝ) / (blockLen P n : ℝ)) := by
 have eM:=(Ya hP) n;have eL:=(Yb hP) n;have ej:0<blockLen P n:=qi P hP.m_le (Ya hP) (Yb hP) n
 have eh:0<blockLen P (n+1):=qi P hP.m_le (Ya hP) (Yb hP) (n+1)
 have eb:(0:ℝ)<(blockLen P n:ℝ):=Nat.cast_pos.mpr ej
 have ee:(0:ℝ)<(blockLen P (n+1):ℝ):=Nat.cast_pos.mpr eh;have hA:=yy P (hP.m_le n) (by omega)
 set bn:=dualBlockA P n;set Y:ℕ:=P.r n*elevOffset P n+P.r n*(P.r n-1)/2
 have ek:blockLen P (n+1)=(P.r n+1)*blockLen P n+Y:=by
  rw[q9 P hP.m_le (Ya hP) (Yb hP) n,Nat.add_assoc]
 have ec :
  (P.r n+1)*qj w bn≤qj w (dualBlockA P (n+1))∧qj w (dualBlockA P (n+1)) ≤
    (P.r n+1)*qj w bn+Y+3*P.r n*w.length:=by
  rw[hA];set ed:=(List.range (P.r n)).map (fun j=>bn++spacerWord P n j)
  have ez:=qR w ed.flatten bn;have et:=qbf w ed;have ev:P.r n*qj w bn≤(ed.map (qj w)).sum:=by
   have eo:P.r n*qj w bn=((List.range (P.r n)).map (fun _=>qj w bn)).sum:=by simp
   rw[eo,List.map_map]
   exact List.sum_le_sum (fun j _ =>ZP (Nat.le_add_right _ _) (qR w bn (spacerWord P n j)).1)
  have ew:(ed.map (qj w)).sum≤P.r n*qj w bn+Y+P.r n*w.length:=by
   have h1:(ed.map (qj w)).sum≤((List.range (P.r n)).map
     (fun j=>(qj w bn+w.length+elevOffset P n)+j)).sum:=by
    rw[List.map_map];refine List.sum_le_sum (fun j hj=>?_)
    have eH:j<P.r n:=YH.mp hj;have hb:=(qR w bn (spacerWord P n j)).2
    have hs:=(yf w (spacerWord P n j)).trans (le_of_eq (qag P hP.m_le (Ya hP) (Yb hP) n (by omega)))
    dsimp only[Function.comp_def];omega
   rw[qb8] at h1
   have h3:P.r n*(qj w bn+w.length+elevOffset P n)+P.r n*(P.r n-1)/2 =
    P.r n*qj w bn+Y+P.r n*w.length:=by
    dsimp only[Y];ring
   omega
  have ef:ed.length=P.r n:=by simp[ed]
  rw[ef] at et;have eF:(P.r n+1)*qj w bn=P.r n*qj w bn+qj w bn:=by ring
  have eE:3*P.r n*w.length=P.r n*w.length+P.r n*w.length+P.r n*w.length:=by ring
  have eG:w.length≤P.r n*w.length :=le_mul_of_one_le_left (Nat.zero_le _) (by omega)
  exact⟨by omega,by omega⟩
 have ei:(qj w bn:ℝ)≤(blockLen P n:ℝ):=by exact_mod_cast yf w bn
 have ey:(Y:ℝ)≤(P.r n:ℝ)*((elevOffset P n+P.r n:ℕ):ℝ):=by
  have el:Y≤P.r n*(elevOffset P n+P.r n):=by
   dsimp only[Y];have eI:P.r n*(P.r n-1)/2≤P.r n*P.r n :=(Zw _ _).trans (Z1 _ (Yt _ _))
   rw[mul_add];omega
  exact_mod_cast el
 have eu : |(qj w (dualBlockA P (n+1)):ℝ)*(blockLen P n:ℝ)-(blockLen P (n+1):ℝ)*(qj w bn:ℝ)| ≤
  ((Y:ℝ)+3*(P.r n:ℝ)*(w.length:ℝ))*(blockLen P n:ℝ):=by
  have eA:((P.r n:ℝ)+1)*(qj w bn:ℝ)≤(qj w (dualBlockA P (n+1)):ℝ):=by exact_mod_cast ec.1
  have eC:(qj w (dualBlockA P (n+1)):ℝ)≤((P.r n:ℝ)+1)*(qj w bn:ℝ)+(Y:ℝ) +
    3*(P.r n:ℝ)*(w.length:ℝ):=by exact_mod_cast ec.2
  have eD:(blockLen P (n+1):ℝ)=((P.r n:ℝ)+1)*(blockLen P n:ℝ)+(Y:ℝ):=by exact_mod_cast ek
  have es:(0:ℝ)≤(Y:ℝ):=zz _;have eK:(0:ℝ)≤(P.r n:ℝ):=zz _;have eN:(0:ℝ)≤(w.length:ℝ):=zz _
  have eB:(0:ℝ)≤(qj w bn:ℝ):=zz _
  have eQ:(0:ℝ)≤(Y:ℝ)*((blockLen P n:ℝ)-(qj w bn:ℝ)) :=YQ es (sub_nonneg.mpr ei)
  have eJ:(0:ℝ)≤(Y:ℝ)*(qj w bn:ℝ):=YQ es eB
  have eP:(0:ℝ)≤3*(P.r n:ℝ)*(w.length:ℝ)*(blockLen P n:ℝ):=by positivity
  have eO:(qj w bn:ℝ)*(blockLen P (n+1):ℝ)=((P.r n:ℝ)+1)*(qj w bn:ℝ)*(blockLen P n:ℝ) +
    (Y:ℝ)*(qj w bn:ℝ):=by rw[eD];ring
  rw[abs_le];constructor
  · linarith [Zp eA (YT eb)]
  · linarith [Zp eC (YT eb)]
 have eg:((P.r n:ℕ):ℝ)*(blockLen P n:ℝ)≤(blockLen P (n+1):ℝ):=by
  have el:P.r n*blockLen P n≤blockLen P (n+1):=by rw[ek,add_mul,one_mul];omega
  exact_mod_cast el
 have en:(0:ℝ)<(P.r n:ℝ):=by exact_mod_cast (show 0<P.r n by omega)
 unfold yU
 change |(qj w (dualBlockA P (n+1)):ℝ)/(blockLen P (n+1):ℝ)-(qj w bn:ℝ)/(blockLen P n:ℝ)| ≤ _
 rw[div_sub_div _ _ (ne_of_gt ee) (ne_of_gt eb),abs_div,abs_of_pos (WM ee eb)]
 calc
  |(qj w (dualBlockA P (n+1)):ℝ)*(blockLen P n:ℝ)-(blockLen P (n+1):ℝ)*(qj w bn:ℝ)| /
   ((blockLen P (n+1):ℝ)*(blockLen P n:ℝ))
    ≤ (((Y:ℝ)+3*(P.r n:ℝ)*(w.length:ℝ))*(blockLen P n:ℝ)) /
     ((blockLen P (n+1):ℝ)*(blockLen P n:ℝ)) :=
     Zn eu (YT (WM ee eb))
  _ = ((Y:ℝ)+3*(P.r n:ℝ)*(w.length:ℝ))/(blockLen P (n+1):ℝ) :=mul_div_mul_right _ _ (YU eb)
  _ ≤ ((P.r n:ℝ)*((elevOffset P n+P.r n:ℕ):ℝ)+3*(P.r n:ℝ)*(w.length:ℝ)) /
   ((P.r n:ℝ)*(blockLen P n:ℝ)):=by
   have ex:0≤(Y:ℝ)+3*(P.r n:ℝ)*(w.length:ℝ):=by positivity
   calc
    ((Y:ℝ)+3*(P.r n:ℝ)*(w.length:ℝ))/(blockLen P (n+1):ℝ)
      ≤ ((Y:ℝ)+3*(P.r n:ℝ)*(w.length:ℝ))/((P.r n:ℝ)*(blockLen P n:ℝ)) :=W8 ex (WM en eb) eg
    _ ≤ _:=by gcongr
  _ ≤ 2*(((elevOffset P n+P.r n:ℕ):ℝ)/(blockLen P n:ℝ))+3*((w.length:ℝ)/(blockLen P n:ℝ)):=by
   have er :
    ((P.r n:ℝ)*((elevOffset P n+P.r n:ℕ):ℝ)+3*(P.r n:ℝ)*(w.length:ℝ)) /
    ((P.r n:ℝ)*(blockLen P n:ℝ)) =
    ((elevOffset P n+P.r n:ℕ):ℝ)/(blockLen P n:ℝ)+3*((w.length:ℝ)/(blockLen P n:ℝ)):=by
    field_simp
   rw[er];have :0≤((elevOffset P n+P.r n:ℕ):ℝ)/(blockLen P n:ℝ):=by positivity
   linarith
private lemma yR {P : zS} (Y : zA P) : Summable (fun n : ℕ => (1 : ℝ) / (blockLen P n : ℝ)) := by
 have eb: ∀ n:ℕ,3^n≤blockLen P n:=by
  intro n
  induction n with
  | zero=>simp[yi]
  | succ n ih =>
   rw[q9 P Y.m_le (Ya Y) (Yb Y) n,pow_succ']
   have h1:3*3^n≤(P.r n+1)*blockLen P n :=zd (by have :=(Ya Y) n;omega) ih
   omega
 refine YX (fun _=>by positivity) (fun n=>?_) (WV (by norm_num) (by norm_num:(1/3:ℝ)<1))
 rw[one_div_pow];exact W9 (by positivity) (by exact_mod_cast eb n)
private lemma qbS {P : zS} (hP : zA P) (w : List Bool) : ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧
  Tendsto (fun n : ℕ => yU w (dualBlockA P n)) atTop (nhds α) := by
 have eb:Summable (fun n:ℕ =>2*(((elevOffset P n+P.r n:ℕ):ℝ)/(blockLen P n:ℝ)) +
   3*((w.length:ℝ)/(blockLen P n:ℝ))):=by
  refine((Yg hP).mul_left 2).add ?_
  have h1:=(yR hP).mul_left (3*(w.length:ℝ));convert h1 using 1
  ext n;ring
 have ec:Summable (fun n:ℕ =>‖yU w (dualBlockA P (n+1))-yU w (dualBlockA P n)‖) :=
  YX (fun _=>norm_nonneg _)
   (fun n=>by
    rw[norm_eq_abs];have :=qcx hP w n
    linarith) eb
 have Y:CauchySeq (fun n:ℕ=>yU w (dualBlockA P n)) :=cauchySeq_of_summable_dist (by
   convert ec using 1
   ext n;rw[dist_comm,Z5,norm_eq_abs])
 obtain⟨α,hα⟩:=cauchySeq_tendsto_of_complete Y
 have h0:0 ≤ α:=ge_of_tendsto' hα (fun _=>by unfold yU;positivity)
 have h1 : α ≤ 1:=le_of_tendsto' hα (fun n=>by
  unfold yU
  exact div_le_one_of_le₀ (by exact_mod_cast yf w _) (by positivity))
 exact⟨α,h0,h1,hα⟩
private lemma qcn {P : zS} (Y : zA P) (w : List Bool) : Tendsto
  (fun n : ℕ => yU w (dualBlockB P n) - yU w (dualBlockA P n))
  atTop (nhds 0) := by
 suffices hsucc:Tendsto
  (fun n:ℕ=>yU w (dualBlockB P (n+1))-yU w (dualBlockA P (n+1)))
  atTop (nhds 0) from
  (tendsto_add_atTop_iff_nat 1).mp hsucc
 let ed:ℕ → ℝ:=fun n =>2*(((elevOffset P n+P.r n:ℕ):ℝ)/(blockLen P n:ℝ)) +
   (4*(w.length:ℝ)+4)*((1:ℝ)/(blockLen P n:ℝ))
 have eb:Tendsto ed atTop (nhds 0):=by
  simpa[ed] using ((Yg Y).tendsto_atTop_zero.const_mul 2).add
   ((yR Y).tendsto_atTop_zero.const_mul (4*(w.length:ℝ)+4))
 refine squeeze_zero_norm (a:=ed) (fun n=>?_) eb
 · rw[norm_eq_abs];have eG:=(Ya Y) n;have eF:=(Yb Y) n;have eg:=qi P Y.m_le (Ya Y) (Yb Y) n
   have ef:=qi P Y.m_le (Ya Y) (Yb Y) (n+1);have hp:=yT P (Y.m_le n);set bn:=dualBlockA P n
   set s0:=spacerWord P n 0;set s1:=spacerWord P n 1
   set ee :=((List.range (P.r n-1)).map (fun i=>bn++spacerWord P n (i+1))).flatten++bn
   have ek:dualBlockA P (n+1)=bn++s0++ee:=by change (dualBlockPair P (n+1)).1=_;rw[hp];rfl
   have ej:dualBlockB P (n+1)=bn++s1++ee:=by change (dualBlockPair P (n+1)).2=_;rw[hp];rfl
   have er:s0.length=elevOffset P n :=qag P Y.m_le (Ya Y) (Yb Y) n (by omega)
   have ev:s1.length=elevOffset P n+1 :=qag P Y.m_le (Ya Y) (Yb Y) n (by omega)
   have ec : |(qj w (dualBlockB P (n+1)):ℝ)-(qj w (dualBlockA P (n+1)):ℝ)| ≤
    (elevOffset P n:ℝ)+1+2*(w.length:ℝ):=by
    have et:=qR w (bn++s0) ee;have eI:=qR w bn s0;have ez:=qR w (bn++s1) ee;have eJ:=qR w bn s1
    have eH:qj w s0≤elevOffset P n:=(yf w s0).trans (le_of_eq er)
    have eL:qj w s1≤elevOffset P n+1 :=(yf w s1).trans (le_of_eq ev);rw[←ek] at et;rw[←ej] at ez
    rw[abs_le];constructor
    · exact_mod_cast (show (-(elevOffset P n+1+2*w.length:ℤ)) ≤
       (qj w (dualBlockB P (n+1)):ℤ)-qj w (dualBlockA P (n+1)) by omega)
    · exact_mod_cast (show (qj w (dualBlockB P (n+1)):ℤ) -
       qj w (dualBlockA P (n+1))≤elevOffset P n+1+2*w.length by omega)
   have eh:(dualBlockB P (n+1)).length=blockLen P (n+1)+1 :=qE P Y.m_le (Ya Y) (Yb Y) (n+1)
   have el:(0:ℝ)<(blockLen P (n+1):ℝ):=Nat.cast_pos.mpr ef
   have en:(0:ℝ)<(blockLen P n:ℝ):=Nat.cast_pos.mpr eg
   have ew:(blockLen P n:ℝ)≤(blockLen P (n+1):ℝ):=by
    exact_mod_cast YT (qp P Y.m_le (Ya Y) (Yb Y) (ze n))
   have eC : |yU w (dualBlockB P (n+1))-yU w (dualBlockA P (n+1))| ≤
    |(qj w (dualBlockB P (n+1)):ℝ)-(qj w (dualBlockA P (n+1)):ℝ)| / (blockLen P (n+1):ℝ) +
    (1:ℝ)/(blockLen P (n+1):ℝ):=by
    unfold yU;rw[eh,Nat.cast_add,Nat.cast_one]
    have ei:((dualBlockA P (n+1)).length:ℝ)=(blockLen P (n+1):ℝ):=rfl;rw[ei]
    have eu:(qj w (dualBlockB P (n+1)):ℝ)≤(blockLen P (n+1):ℝ)+1:=by
     exact_mod_cast (yf w _).trans (le_of_eq eh)
    have ey : |(qj w (dualBlockB P (n+1)):ℝ)/((blockLen P (n+1):ℝ)+1) -
     (qj w (dualBlockB P (n+1)):ℝ)/(blockLen P (n+1):ℝ)| ≤
     1/(blockLen P (n+1):ℝ):=by
     have es:(qj w (dualBlockB P (n+1)):ℝ)/((blockLen P (n+1):ℝ)+1) -
      (qj w (dualBlockB P (n+1)):ℝ)/(blockLen P (n+1):ℝ) =
      -((qj w (dualBlockB P (n+1)):ℝ)/(((blockLen P (n+1):ℝ)+1)*(blockLen P (n+1):ℝ))):=by
      field_simp;ring
     rw[es,abs_neg,zE (by positivity)]
     calc
      (qj w (dualBlockB P (n+1)):ℝ)/(((blockLen P (n+1):ℝ)+1)*(blockLen P (n+1):ℝ))
        ≤ ((blockLen P (n+1):ℝ)+1)/(((blockLen P (n+1):ℝ)+1)*(blockLen P (n+1):ℝ)):=by gcongr
      _ = 1/(blockLen P (n+1):ℝ):=by field_simp
    have eA : |(qj w (dualBlockB P (n+1)):ℝ)/(blockLen P (n+1):ℝ) -
     (qj w (dualBlockA P (n+1)):ℝ)/(blockLen P (n+1):ℝ)| =
     |(qj w (dualBlockB P (n+1)):ℝ)-(qj w (dualBlockA P (n+1)):ℝ)| / (blockLen P (n+1):ℝ):=by
     rw[←sub_div,WI,abs_of_pos el]
    calc
     |(qj w (dualBlockB P (n+1)):ℝ)/((blockLen P (n+1):ℝ)+1) -
      (qj w (dualBlockA P (n+1)):ℝ)/(blockLen P (n+1):ℝ)|
       ≤ |(qj w (dualBlockB P (n+1)):ℝ)/((blockLen P (n+1):ℝ)+1) -
        (qj w (dualBlockB P (n+1)):ℝ)/(blockLen P (n+1):ℝ)| +
        |(qj w (dualBlockB P (n+1)):ℝ)/(blockLen P (n+1):ℝ) -
         (qj w (dualBlockA P (n+1)):ℝ)/(blockLen P (n+1):ℝ)| :=
        abs_sub_le _ _ _
     _ ≤ _:=by linarith
   calc
    |yU w (dualBlockB P (n+1))-yU w (dualBlockA P (n+1))|
      ≤ ((elevOffset P n:ℝ)+1+2*(w.length:ℝ)+1)/(blockLen P (n+1):ℝ):=by
       have :=Zn ec (YT el)
       linarith [add_div ((elevOffset P n:ℝ)+1+2*(w.length:ℝ)) 1 (blockLen P (n+1):ℝ)]
    _ ≤ ((elevOffset P n:ℝ)+2+2*(w.length:ℝ))/(blockLen P n:ℝ):=by
     have :(elevOffset P n:ℝ)+1+2*(w.length:ℝ)+1=(elevOffset P n:ℝ)+2+2*(w.length:ℝ):=by ring
     rw[this];exact W8 (by positivity) en ew
    _ ≤ 2*(((elevOffset P n+P.r n:ℕ):ℝ)/(blockLen P n:ℝ)) +
     (4*(w.length:ℝ)+4)*((1:ℝ)/(blockLen P n:ℝ)):=by
     have he:(elevOffset P n:ℝ)≤((elevOffset P n+P.r n:ℕ):ℝ):=by exact_mod_cast Nat.le_add_right _ _
     have eo:0≤((elevOffset P n+P.r n:ℕ):ℝ)/(blockLen P n:ℝ):=by positivity
     have ex:0≤(w.length:ℝ)/(blockLen P n:ℝ):=by positivity
     have eB:0≤(1:ℝ)/(blockLen P n:ℝ):=by positivity
     have eK:((elevOffset P n:ℝ)+2+2*(w.length:ℝ))/(blockLen P n:ℝ) =
      (elevOffset P n:ℝ)/(blockLen P n:ℝ)+2*((1:ℝ)/(blockLen P n:ℝ)) +
       2*((w.length:ℝ)/(blockLen P n:ℝ)):=by ring
     have eD:(4*(w.length:ℝ)+4)*((1:ℝ)/(blockLen P n:ℝ))=4*((w.length:ℝ)/(blockLen P n:ℝ)) +
       4*((1:ℝ)/(blockLen P n:ℝ)):=by ring
     have eE:(elevOffset P n:ℝ)/(blockLen P n:ℝ)≤((elevOffset P n+P.r n:ℕ):ℝ)/(blockLen P n:ℝ) :=
      Zn he (YT en)
     linarith
private lemma qcX {M : List (List Bool)} {H R : ℕ}
 (eb : ∀ v ∈ M, v.length ≤ H) (hR : R ≤ M.flatten.length) :
 ∃ (Y : List (List Bool)) (r : List Bool),
  (∀ v ∈ Y, v ∈ M) ∧ r.length ≤ H ∧ M.flatten.take R = Y.flatten ++ r := by
 induction M generalizing R with
 | nil =>
  have ee:R=0:=by simpa using hR
  subst ee;exact⟨[],[],by simp,Nat.zero_le _,rfl⟩
 | cons v vs ih =>
  have eh:v.length≤H:=eb v List.mem_cons_self;by_cases ef:R≤v.length
  · refine⟨[],v.take R,by simp,by rw[List.length_take];omega,?_⟩
    rw[List.flatten_cons,List.take_append_of_le_length ef];simp
  · simp only[List.flatten_cons,List.length_append] at hR
    obtain⟨Y,r,ec,ed,eg⟩ :=
     ih (R:=R-v.length) (fun w hw=>eb w (List.mem_cons_of_mem v hw)) (by omega)
    refine⟨v :: Y,r,?_,ed,?_⟩
    · intro w hw;rcases List.mem_cons.mp hw with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem v (ec w h)
    · rw[List.flatten_cons,List.take_append,List.take_of_length_le (by omega),
       eg,List.flatten_cons,ZC]
private lemma qb9 {L : List (List Bool)} {H s Q : ℕ}
 (eb : ∀ u ∈ L, u.length ≤ H) (hs : s + Q ≤ L.flatten.length) :
 ∃ (Y : List (List Bool)) (p q : List Bool),(∀ u ∈ Y, u ∈ L) ∧ p.length ≤ H ∧ q.length ≤ H ∧
  (L.flatten.drop s).take Q = p ++ Y.flatten ++ q := by
 induction L generalizing s Q with
 | nil =>
  simp only[List.flatten_nil,List.length_nil] at hs;have ej:Q=0:=by omega
  subst ej;exact⟨[],[],[],by simp,Nat.zero_le _,Nat.zero_le _,by simp⟩
 | cons u us ih =>
  simp only[List.flatten_cons,List.length_append] at hs;have en:u.length≤H:=eb u List.mem_cons_self
  by_cases el:s<u.length
  · by_cases eh:s+Q≤u.length
    · refine⟨[],(u.drop s).take Q,[],by simp,?_,Nat.zero_le _,?_⟩
      · rw[List.length_take,List.length_drop];omega
      · rw[List.flatten_cons,List.drop_append_of_le_length (by omega),
         YO (by rw[List.length_drop];omega)]
        simp
    · set p:=u.drop s;have ee:p.length=u.length-s:=ZA
      obtain⟨eg,r,ec,ei,ef⟩ :=qcX (fun v hv=>eb v (List.mem_cons_of_mem u hv))
        (R:=Q-p.length) (by omega)
      refine⟨eg,p,r,fun v hv=>List.mem_cons_of_mem u (ec v hv),by omega,ei,?_⟩
      rw[List.flatten_cons,List.drop_append_of_le_length (by omega),List.take_append,ZA,
       List.take_of_length_le (by rw[List.length_drop];omega),
       ← ee,ef,ZC]
  · obtain⟨Y,p,q,ed,hp,hq,ek⟩ :=
     ih (fun v hv=>eb v (List.mem_cons_of_mem u hv)) (s:=s-u.length) (Q:=Q) (by omega)
    refine⟨Y,p,q,fun v hv=>List.mem_cons_of_mem u (ed v hv),hp,hq,?_⟩
    rw[List.flatten_cons,List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append]
    exact ek
private lemma qco {L : List (List Bool)} {w : List Bool} {α ε : ℝ} {H : ℕ}
 (el : ∀ u ∈ L, u.length ≤ H)
 (ei : ∀ u ∈ L, |(qj w u : ℝ) - α * (u.length : ℝ)| ≤ ε * (u.length : ℝ))
 (eg : ∀ u ∈ L, (w.length : ℝ) ≤ ε * (u.length : ℝ))
 (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hε0 : 0 < ε)
 {s Q : ℕ} (hQ : 0 < Q) (hs : s + Q ≤ L.flatten.length) :
 |(qj w ((L.flatten.drop s).take Q) : ℝ) / (Q : ℝ) - α| ≤
  2 * ε + (6 * (H : ℝ) + 4 * (w.length : ℝ)) / (Q : ℝ) := by
 obtain⟨Y,p,q,ef,es,er,eb⟩:=qb9 el hs;set M:=Y.flatten.length;have et:Q=p.length+M+q.length:=by
  have :=congrArg List.length eb
  rw[List.length_take,Nat.min_eq_left (by rw[List.length_drop];omega),Z6,Z6] at this
  exact this
 have ek:=qbf w Y;have ed : |((Y.map (qj w)).sum:ℝ) - α * (M:ℝ)| ≤ ε * (M:ℝ):=by
  have : ∀ K:List (List Bool),(∀ u∈K,u∈L) → |((K.map (qj w)).sum:ℝ) - α * (K.flatten.length:ℝ)| ≤
    ε * (K.flatten.length:ℝ):=by
   intro K hK
   induction K with
   | nil=>simp
   | cons u us ih =>
    simp only[List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,Nat.cast_add]
    have hu:=ei u (hK u List.mem_cons_self);have en:=ih (fun v hv=>hK v (List.mem_cons_of_mem u hv))
    rw[abs_le] at hu en ⊢;constructor <;> linarith
  exact this Y ef
 have ej:(Y.length:ℝ)*(w.length:ℝ) ≤ ε * (M:ℝ):=by
  have : ∀ K:List (List Bool),(∀ u∈K,u∈L) → (K.length:ℝ)*(w.length:ℝ) ≤ ε * (K.flatten.length:ℝ):=by
   intro K hK
   induction K with
   | nil=>simp
   | cons u us ih =>
    simp only[List.length_cons,List.flatten_cons,List.length_append,Nat.cast_add,Nat.cast_one]
    have hu:=eg u (hK u List.mem_cons_self);have en:=ih (fun v hv=>hK v (List.mem_cons_of_mem u hv))
    linarith
  exact this Y ef
 have ee : |(qj w Y.flatten:ℝ) - α * (M:ℝ)| ≤ 2 * ε * (M:ℝ):=by
  have ex:((Y.map (qj w)).sum:ℝ)≤(qj w Y.flatten:ℝ):=by exact_mod_cast ek.1
  have ey:(qj w Y.flatten:ℝ)≤((Y.map (qj w)).sum:ℝ)+(Y.length:ℝ)*(w.length:ℝ):=by
   exact_mod_cast ek.2
  rw[abs_le] at ed ⊢;constructor <;> linarith
 have eB:=qR w (p++Y.flatten) q;have eA:=qR w p Y.flatten;have eu:qj w p≤H:=(yf w p).trans es
 have ev:qj w q≤H:=(yf w q).trans er;set W:=(L.flatten.drop s).take Q
 have eo:(qj w Y.flatten:ℝ)≤(qj w W:ℝ):=by
  rw[eb];exact_mod_cast (show qj w Y.flatten≤qj w (p++Y.flatten++q) by omega)
 have ew:(qj w W:ℝ)≤(qj w Y.flatten:ℝ)+2*(H:ℝ)+2*(w.length:ℝ):=by
  rw[eb];exact_mod_cast (show qj w (p++Y.flatten++q)≤qj w Y.flatten+2*H+2*w.length by omega)
 have eD:(Q:ℝ)-2*(H:ℝ)≤(M:ℝ)∧(M:ℝ)≤(Q:ℝ):=by
  have h1:Q≤M+2*H:=by omega
  have h2:M≤Q:=by omega
  constructor
  · have :(Q:ℝ)≤(M:ℝ)+2*(H:ℝ):=by exact_mod_cast h1
    linarith
  · exact_mod_cast h2
 have ec : |(qj w W:ℝ) - α * (Q:ℝ)| ≤ 2 * ε * (Q:ℝ)+(6*(H:ℝ)+4*(w.length:ℝ)):=by
  rw[abs_le] at ee ⊢;have hαdiff : |α * (M:ℝ) - α * (Q:ℝ)| ≤ 2*(H:ℝ):=by
   rw[abs_le];constructor <;> nlinarith
  rw[abs_le] at hαdiff;have ez:(0:ℝ)≤(w.length:ℝ):=zz _;have eC:(0:ℝ)≤(H:ℝ):=zz _
  have hεM:2 * ε * (M:ℝ)≤2 * ε * (Q:ℝ):=by nlinarith
  constructor <;> linarith
 have eh:(0:ℝ)<(Q:ℝ):=Nat.cast_pos.mpr hQ;rw[div_sub' (YU eh),mul_comm (Q:ℝ) α,WI,abs_of_pos eh]
 calc
  |(qj w W:ℝ) - α * (Q:ℝ)| / (Q:ℝ)≤(2 * ε * (Q:ℝ)+(6*(H:ℝ)+4*(w.length:ℝ)))/(Q:ℝ) :=Zn ec (YT eh)
  _ = 2 * ε + (6*(H:ℝ)+4*(w.length:ℝ))/(Q:ℝ):=by field_simp
private lemma qbL (w : List Bool) (hw : w ≠ []) (x : ℤ → Bool) (Q : ℕ) : (∑ t ∈ range Q,
  if shift^[t] x ∈ cylinder w then (1 : ℝ) else 0) =
  (qj w (extractWord x 0 (Q + w.length - 1)) : ℝ) := by
 have hℓ : 1≤w.length:=List.length_pos_iff.mpr hw;unfold qj;rw[if_neg (by omega:w.length≠0),qe]
 have Y:Q+w.length-1+1-w.length=Q:=by
  cases Q with
  | zero=>omega
  | succ Q=>omega
 rw[Y]
 have ec:((List.range Q).filter
  (fun t=>((extractWord x 0 (Q+w.length-1)).drop t).take w.length == w)).length =
  ((range Q).filter (fun t=>shift^[t] x∈cylinder w)).card:=by
  rw[card_filter,sum_range]
  have eg: ∀(n:ℕ) (p:ℕ → Bool),
   ((List.range n).filter p).length = ∑ i:Fin n,if p i.1=true then 1 else 0:=by
   intro n p
   induction n with
   | zero=>simp
   | succ n ih =>
    rw[List.range_succ,List.filter_append,List.length_append,ih,Fin.sum_univ_castSucc]
    by_cases ef:p n=true <;> simp[ef]
  rw[eg];refine Za rfl (fun ⟨t,ht⟩ _=>?_)
  have eb:(((extractWord x 0 (Q+w.length-1)).drop t).take w.length == w)=true ↔
   shift^[t] x∈cylinder w:=by
   rw[beq_iff_eq];change _↔OccursAt w (shift^[t] x) 0
   rw[show shift^[t] x=shiftInt (t:ℤ) x from (qG t x).symm,qbj,zero_add,qk]
   have eh:((extractWord x 0 (Q+w.length-1)).drop t).take w.length =
    extractWord x (t:ℤ) w.length:=by
    have ed:(((extractWord x 0 (Q+w.length-1)).drop t).take w.length).length=w.length:=by
     rw[List.length_take,List.length_drop,qe];omega
    refine List.ext_getElem (by rw[ed,qe]) (fun i ei ee=>?_)
    rw[qe] at ee;rw[List.getElem_take,List.getElem_drop,qx _ _ _ (t+i) (by omega),qx _ _ _ i ee]
    congr 1;omega
   rw[eh]
  by_cases hc:shift^[t] x∈cylinder w
  · rw[if_pos hc,if_pos (eb.mpr hc)]
  · rw[if_neg hc,if_neg (mt eb.mp hc)]
 rw[ec,card_filter];push_cast
 rfl
private lemma qaw {P : zS} (hP : zA P) (w : List Bool) :
 ∃ α : ℝ, ∀ ε : ℝ, 0 < ε → ∃ ei : ℕ, 1 ≤ ei ∧ ∀ Q ≥ ei, ∀ x ∈ Xp P,|((Q : ℝ)⁻¹) * (∑ t ∈ range Q,
    if shift^[t] x ∈ cylinder w then (1 : ℝ) else 0) - α| < ε := by
 by_cases hw:w=[]
 · subst hw;refine⟨1,fun ε hε=>⟨1,le_rfl,fun Q hQ x _=>?_⟩⟩
   have eH: ∀ t:ℕ,shift^[t] x∈cylinder []:=fun _=>fun i=>Fin.elim0 i
   have ej:(Q:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
   simp only[if_pos (eH _),sum_const,Finset.card_range,nsmul_eq_mul,mul_one,
    inv_mul_cancel₀ ej,sub_self,abs_zero]
   exact hε
 · obtain⟨α,hα0,hα1,hα_lim⟩:=qbS hP w
   have eu:Tendsto (fun n:ℕ=>yU w (dualBlockB P n))
    atTop (nhds α):=by
    simpa using (qcn hP w).add hα_lim
   refine⟨α,fun ε hε=>?_⟩
   set δ : ℝ:=ε / 4;have hδ : 0 < δ:=by positivity
   have ef:Tendsto
    (fun n:ℕ=>(w.length:ℝ)/(blockLen P n:ℝ)) atTop (nhds 0):=by
    simpa[div_eq_mul_inv] using (yR hP).tendsto_atTop_zero.const_mul (w.length:ℝ)
   obtain⟨ex,eB⟩:=(zD.mp hα_lim) δ hδ;obtain⟨ey,eC⟩:=(zD.mp eu) δ hδ;obtain⟨es,en⟩:=(zD.mp ef) δ hδ
   set ec:ℕ:=max (max ex ey) es;obtain⟨ev,eA⟩:=(Xo.mp (Yf hP)) ec;set eh:ℕ:=max ec ev
   set H:ℕ:=blockLen P eh+1;have el:=qp P hP.m_le (Ya hP) (Yb hP)
   have ed: ∀ u∈qai P ec eh,|(qj w u:ℝ) - α * (u.length:ℝ)| ≤ δ * (u.length:ℝ):=by
    rintro u ⟨k,hkm,_,rfl | rfl⟩
    · have hk:ex≤k:=ZP (ZP (ZS _ _) (ZS _ _)) hkm;have hd:=YT (eB k hk);rw[Z5] at hd
      have Y:(0:ℝ)<((dualBlockA P k).length:ℝ) :=Nat.cast_pos.mpr (qi P hP.m_le (Ya hP) (Yb hP) k)
      unfold yU at hd;rw[div_sub' (ne_of_gt Y),mul_comm _ α,abs_div,abs_of_pos Y,zF Y] at hd
      exact hd
    · have hk:ey≤k:=ZP (ZP (ZT _ _) (ZS _ _)) hkm;have hd:=YT (eC k hk);rw[Z5] at hd
      have Y:(0:ℝ)<((dualBlockB P k).length:ℝ):=by rw[qE P hP.m_le (Ya hP) (Yb hP) k];positivity
      unfold yU at hd;rw[div_sub' (ne_of_gt Y),mul_comm _ α,abs_div,abs_of_pos Y,zF Y] at hd
      exact hd
   have ee: ∀ u∈qai P ec eh,(w.length:ℝ) ≤ δ * (u.length:ℝ):=by
    rintro u ⟨k,hkm,_,rfl | rfl⟩
    · have hk:es≤k:=ZP (ZT _ _) hkm;have hd:=YT (en k hk)
      have Y:(0:ℝ)<(blockLen P k:ℝ) :=Nat.cast_pos.mpr (qi P hP.m_le (Ya hP) (Yb hP) k)
      rw[Z5,sub_zero,zE (by positivity),zF Y] at hd
      exact hd
    · have hk:es≤k:=ZP (ZT _ _) hkm;have hd:=YT (en k hk)
      have Y:(0:ℝ)<(blockLen P k:ℝ) :=Nat.cast_pos.mpr (qi P hP.m_le (Ya hP) (Yb hP) k)
      rw[Z5,sub_zero,zE (by positivity),zF Y] at hd
      rw[qE P hP.m_le (Ya hP) (Yb hP) k,Nat.cast_add,Nat.cast_one];linarith
   set C:ℝ:=6*(H:ℝ)+6*(w.length:ℝ)+1;set ei:ℕ:=max 1 (Nat.ceil (C / δ)+1)
   refine⟨ei,ZS _ _,fun Q hQ x hx=>?_⟩
   have eP:1≤Q:=ZP (ZS _ _) hQ;have eR:C/(Q:ℝ) < δ:=by
    have eI:C / δ < (Q:ℝ):=by
     have h1:Nat.ceil (C / δ)+1≤Q:=ZP (ZT _ _) hQ;have h2:C / δ ≤ (Nat.ceil (C / δ):ℝ):=YD _
     have h3:(Nat.ceil (C / δ):ℝ)+1≤(Q:ℝ):=by exact_mod_cast h1
     linarith
    have ej:(0:ℝ)<(Q:ℝ):=Nat.cast_pos.mpr (by omega)
    rw[Wo ej];linarith [(Wo hδ).mp eI]
   rw[qbL w hw x Q];set Q':ℕ:=Q+w.length-1;have hℓ : 1≤w.length:=List.length_pos_iff.mpr hw
   have eg:0<Q':=by omega
   have eo:Q≤Q':=by omega
   obtain⟨eK,ez⟩:=hx 0 Q';set N:=max eh eK
   have ew:extractWord x 0 Q' <:+: dualBlockA P N :=ez.trans (yr P hP.m_le (ZT _ _))
   obtain⟨L,hL,eE⟩ :=(qaq P hP.m_le (Ya hP) (ZS ec ev) (fun k hk=>eA k (ZP (ZT _ _) hk))
     N (ZS _ _)).1
   rw[←eE,qg,qe] at ew;obtain⟨s,hs,eF⟩:=ew;have eG: ∀ u∈L,u.length≤H:=by
    intro u hu;obtain⟨k,_,eJ,rfl | rfl⟩:=hL u hu
    · exact Nat.le_succ_of_le (el.monotone eJ)
    · rw[qE P hP.m_le (Ya hP) (Yb hP) k];exact Nat.succ_le_succ (el.monotone eJ)
   have eL:=qco eG
    (fun u hu=>ed u (hL u hu)) (fun u hu=>ee u (hL u hu))
    hα0 hα1 hδ eg hs
   rw[eF] at eL;set eb:=(qj w (extractWord x 0 Q'):ℝ)
   have et:eb≤(Q':ℝ) :=Zs.mpr ((yf w _).trans (le_of_eq (qe x 0 Q')))
   have ej:(0:ℝ)<(Q:ℝ):=Nat.cast_pos.mpr (by omega)
   have eM:(0:ℝ)<(Q':ℝ):=Nat.cast_pos.mpr eg;have ek : |eb/(Q:ℝ)-eb/(Q':ℝ)| ≤ (w.length:ℝ)/(Q:ℝ):=by
    have eO:eb/(Q:ℝ)-eb/(Q':ℝ)=eb*((Q':ℝ)-(Q:ℝ))/((Q:ℝ)*(Q':ℝ)):=by field_simp
    have er:0≤(Q':ℝ)-(Q:ℝ):=sub_nonneg.mpr (by exact_mod_cast eo)
    have eD:(Q':ℝ)-(Q:ℝ)≤(w.length:ℝ):=by
     have eN:Q'≤Q+w.length:=by omega
     have eS:(Q':ℝ)≤(Q:ℝ)+(w.length:ℝ):=by exact_mod_cast eN
     linarith
    rw[eO,zE (YR (YQ (zz _) er) (by positivity))]
    calc
     eb*((Q':ℝ)-(Q:ℝ))/((Q:ℝ)*(Q':ℝ))
       ≤ (Q':ℝ)*(w.length:ℝ)/((Q:ℝ)*(Q':ℝ)) :=Zn
         (mul_le_mul et eD er (YT eM)) (by positivity)
     _ = (w.length:ℝ)/(Q:ℝ):=by field_simp
   have eQ:(6*(H:ℝ)+4*(w.length:ℝ))/(Q':ℝ)+(w.length:ℝ)/(Q:ℝ)≤C/(Q:ℝ):=by
    have h1:(6*(H:ℝ)+4*(w.length:ℝ))/(Q':ℝ)≤(6*(H:ℝ)+4*(w.length:ℝ))/(Q:ℝ) :=
     W8 (by positivity) ej (by exact_mod_cast eo)
    have h2:(6*(H:ℝ)+4*(w.length:ℝ))/(Q:ℝ)+(w.length:ℝ)/(Q:ℝ)≤C/(Q:ℝ):=by
     rw[←add_div];refine Zn ?_ (YT ej)
     dsimp[C];linarith [show (0:ℝ)≤(w.length:ℝ) from zz _]
    linarith
   rw[inv_mul_eq_div]
   calc
    |eb/(Q:ℝ) - α| ≤ |eb/(Q:ℝ)-eb/(Q':ℝ)| + |eb/(Q':ℝ) - α|:=abs_sub_le _ _ _
    _ ≤ (w.length:ℝ)/(Q:ℝ)+(2 * δ + (6*(H:ℝ)+4*(w.length:ℝ))/(Q':ℝ)):=zv ek eL
    _ ≤ 2 * δ + C/(Q:ℝ):=by linarith
    _ < 2 * δ + δ:=by linarith
    _ < ε:=by dsimp[δ];linarith
private lemma y3 {X : Set (ℤ → Bool)} (ed : IsClosed X) {μ : ZV (ℤ → Bool)}
 (hμ : Xj X μ) {w : List Bool} {α : ℝ}
 (ei : ∀ ε : ℝ, 0 < ε → ∃ Q₀ : ℕ, 1 ≤ Q₀ ∧ ∀ Q ≥ Q₀, ∀ x ∈ X,|((Q : ℝ)⁻¹) * (∑ t ∈ range Q,
    if shift^[t] x ∈ cylinder w then (1 : ℝ) else 0) - α| < ε) :
 (μ (cylinder w)).toReal = α := by
 have :XY μ:=hμ.1;refine eq_of_forall_dist_le (fun ε hε=>?_)
 obtain⟨Q,eo,hQ⟩:=ei ε hε
 let g:(ℤ → Bool) → ℝ:=fun x =>((Q:ℝ)⁻¹) * ∑ t∈range Q,
   (shift^[t] ⁻¹' cylinder w).indicator (fun _=>(1:ℝ)) x
 have hC:zi (cylinder w):=q5 w
 have Y: ∀ t:ℕ,zn
   ((shift^[t] ⁻¹' cylinder w).indicator (fun _:ℤ → Bool=>(1:ℝ))) μ :=
  fun t=>(Zl (1:ℝ)).indicator ((yC.iterate t) hC)
 have eb:zn g μ :=(Y0 _ (fun t _=>Y t)).const_mul _
 have ec: ∀ t:ℕ,(∫ x,(shift^[t] ⁻¹' cylinder w).indicator (fun _=>(1:ℝ)) x ∂μ) =
   (μ (cylinder w)).toReal:=by
  intro t;have hm:zi (shift^[t] ⁻¹' cylinder w):=(yC.iterate t) hC
  rw[MeasureTheory.integral_indicator hm,MeasureTheory.setIntegral_const,smul_eq_mul,mul_one,Zg,
   (hμ.2.2.iterate t).measure_preimage hC.nullMeasurableSet]
 have ef:(∫ x,g x ∂μ)=(μ (cylinder w)).toReal:=by
  dsimp only[g];rw[MeasureTheory.integral_const_mul,Y1 _ (fun t _=>Y t)]
  simp only[ec,sum_const,ZM,nsmul_eq_mul];have en:(Q:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
  field_simp
 have ej: ∀ᵐ x ∂μ,x∈X:=by
  rw[XC];have eh:{x:ℤ → Bool | x∉X}=Xᶜ:=rfl;rw[eh,prob_compl_eq_zero_iff ed.measurableSet]
  exact hμ.2.1
 have ee: ∀ᵐ x ∂μ,‖g x - α‖ ≤ ε:=by
  filter_upwards [ej] with x hx
  rw[norm_eq_abs];refine YT ?_
  have el:g x=((Q:ℝ)⁻¹) * ∑ t∈range Q,if shift^[t] x∈cylinder w then (1:ℝ) else 0:=by
   dsimp only[g];congr 1;refine Za rfl (fun t _=>?_)
   by_cases hc:shift^[t] x∈cylinder w
   · have eg:x∈shift^[t] ⁻¹' cylinder w:=hc;rw[Z3 eg,if_pos hc]
   · have eg:x∉shift^[t] ⁻¹' cylinder w:=hc;rw[Z4 eg,if_neg hc]
  rw[el];exact hQ Q le_rfl x hx
 rw[Z5,←ef];have ek:(∫ x,g x ∂μ) - α = ∫ x,(g x - α) ∂μ:=by
  rw[MeasureTheory.integral_sub eb (MeasureTheory.integrable_const α),
   integral_const,probReal_univ,one_smul]
 rw[ek,←norm_eq_abs]
 calc
  ‖∫ x,(g x - α) ∂μ‖ ≤ ∫ x,‖g x - α‖ ∂μ:=W5 _
  _ ≤ ∫ _,ε ∂μ :=integral_mono_ae (eb.sub (Zl α)).norm
    (Zl ε) ee
  _ = ε:=by rw[integral_const,probReal_univ,one_smul]
private lemma qaY {μ ν : ZV (ℤ → Bool)} [XY μ] [XY ν] (hμs : zo shift μ μ) (hνs : zo shift ν ν)
 (eo : ∀ w : List Bool, μ (cylinder w) = ν (cylinder w)) :
 μ = ν := by
 let S:Set (Set (ℤ → Bool)) :={E | ∃(I:Finset ℤ) (f:ℤ → Bool),E={x:ℤ → Bool | ∀ i∈I,x i=f i}}
 have ew:IsPiSystem S:=by
  rintro E₁ ⟨I₁,f₁,rfl⟩ E₂ ⟨I₂,f₂,rfl⟩ ⟨x₀,ec,ed⟩;refine⟨I₁∪I₂,x₀,?_⟩
  ext y;constructor
  · rintro⟨hy₁,hy₂⟩ i hi;rcases Finset.mem_union.mp hi with h | h
    · rw[hy₁ i h,ec i h]
    · rw[hy₂ i h,ed i h]
  · intro hy;exact⟨fun i hi=>by rw[hy i (ZH _ hi),ec i hi],fun i hi=>by rw[hy i (ZI _ hi),ed i hi]⟩
 have eu:(inferInstance:MeasurableSpace (ℤ → Bool))=MeasurableSpace.generateFrom S:=by
  apply WB
  · rw[MeasurableSpace.pi_eq_generateFrom_projections];refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨i,B,_,rfl⟩;by_cases hf:false∈B <;> by_cases ht:true∈B
    · have h1:(eval i:(ℤ → Bool) → Bool) ⁻¹' B=Set.univ:=by
       ext x;change x i∈B↔True;cases h:x i <;> simp[hf,ht]
      rw[h1];exact @MeasurableSet.univ _ (MeasurableSpace.generateFrom S)
    · have h1:(eval i:(ℤ → Bool) → Bool) ⁻¹' B =
       {x:ℤ → Bool | ∀ k∈({i}:Finset ℤ),x k=(fun _=>false) k}:=by
       ext x;change x i∈B↔_;simp only[Finset.mem_singleton,forall_eq]
       cases h:x i <;> simp[h,hf,ht]
      rw[h1];exact MeasurableSpace.measurableSet_generateFrom ⟨{i},fun _=>false,rfl⟩
    · have h1:(eval i:(ℤ → Bool) → Bool) ⁻¹' B =
       {x:ℤ → Bool | ∀ k∈({i}:Finset ℤ),x k=(fun _=>true) k}:=by
       ext x;change x i∈B↔_;simp only[Finset.mem_singleton,forall_eq]
       cases h:x i <;> simp[h,hf,ht]
      rw[h1];exact MeasurableSpace.measurableSet_generateFrom ⟨{i},fun _=>true,rfl⟩
    · have h1:(eval i:(ℤ → Bool) → Bool) ⁻¹' B = ∅:=by
       ext x;change x i∈B↔False;cases h:x i <;> simp[hf,ht]
      rw[h1];exact @MeasurableSet.empty _ (MeasurableSpace.generateFrom S)
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨I,f,rfl⟩
    have h1:{x:ℤ → Bool | ∀ i∈I,x i=f i} = ⋂ i∈I,(fun x:ℤ → Bool=>x i) ⁻¹' ({f i}:Set Bool):=by
     ext x;simp
    rw[h1]
    exact MeasurableSet.biInter I.countable_toSet (fun i _ =>
     (measurable_pi_apply i) (MeasurableSet.singleton (f i)))
 have eb: ∀(ρ : ZV (ℤ → Bool)),zo shift ρ ρ →
  ∀(j:ℤ) (w:List Bool),ρ {x | OccursAt w x j} = ρ (cylinder w):=by
  intro ρ hρ j w
  induction j using Int.induction_on with
  | zero=>rfl
  | succ n ih =>
   have ek:shift ⁻¹' {x | OccursAt w x (n:ℤ)}={x | OccursAt w x ((n:ℤ)+1)}:=by
    ext x;change OccursAt w (shift x) (n:ℤ)↔OccursAt w x ((n:ℤ)+1);simp only[OccursAt,shift]
    exact⟨fun h i=>by convert h i using 2;omega,fun h i=>by convert h i using 2;omega⟩
   rw[←ek,hρ.measure_preimage (yq w _).nullMeasurableSet,ih]
  | pred n ih =>
   have ek:shift ⁻¹' {x | OccursAt w x (-(n:ℤ)-1)}={x | OccursAt w x (-(n:ℤ))}:=by
    ext x;change OccursAt w (shift x) (-(n:ℤ)-1)↔OccursAt w x (-(n:ℤ));simp only[OccursAt,shift]
    exact⟨fun h i=>by convert h i using 2;omega,fun h i=>by convert h i using 2;omega⟩
   rw[←ih,←ek,hρ.measure_preimage (yq w _).nullMeasurableSet]
 have eg: ∀(I:Finset ℤ) (f:ℤ → Bool),μ {x | ∀ i∈I,x i=f i} = ν {x | ∀ i∈I,x i=f i}:=by
  intro I f;set N:ℕ:=I.sup (fun i=>i.natAbs)
  have hI: ∀ i∈I, -(N:ℤ)≤ i∧i < -(N:ℤ)+((2*N+1:ℕ):ℤ):=by
   intro i hi;have es:(i.natAbs:ℤ)≤(N:ℤ):=Int.ofNat_le.mpr (Finset.le_sup hi)
   rw[Int.natCast_natAbs] at es;have :=abs_le.mp es;omega
  set q:ℕ:=2*N+1
  let ef:Finset (Fin q → Bool):=Finset.univ.filter (fun g =>
   ∀ i:I,g ⟨(i.1+(N:ℤ)).toNat,by have :=hI i.1 i.2;omega⟩=f i.1)
  let Y:(Fin q → Bool) → List Bool:=List.ofFn
  have el:{x:ℤ → Bool | ∀ i∈I,x i=f i} = ⋃ g∈ef,{x:ℤ → Bool | OccursAt (Y g) x (-(N:ℤ))}:=by
   ext x;simp only[ZN,ZJ,Finset.mem_univ,true_and,ef];constructor
   · intro hx;let gx:Fin q → Bool:=fun k=>x (-(N:ℤ)+(k.1:ℤ))
     refine⟨gx,fun ⟨i,hi⟩=>?_,fun ⟨k,hk⟩=>?_⟩
     · dsimp only[gx];have ee : -(N:ℤ)+(((i+(N:ℤ)).toNat:ℕ):ℤ)=i:=by have :=hI i hi;omega
       rw[ee];exact hx i hi
     · simp only[Y,List.length_ofFn] at hk;simp only[Y,List.getElem_ofFn,gx]
   · rintro⟨g,hg,hocc⟩ i hi;have ex:=hI i hi;set k:ℕ:=(i+(N:ℤ)).toNat;have hk:k<q:=by omega
     have en:(Y g).length=q:=List.length_ofFn;have h1:=hocc ⟨k,en.symm▸hk⟩
     have ee : -(N:ℤ)+(k:ℤ)=i:=by omega
     rw[ee,List.getElem_ofFn] at h1;rw[h1];exact hg ⟨i,hi⟩
  have ei:XX (ef:Set (Fin q → Bool))
   (fun g=>{x:ℤ → Bool | OccursAt (Y g) x (-(N:ℤ))}):=by
   intro er _ et _ ev;refine X1.mpr (fun x ec ed=>ev ?_)
   funext ⟨k,hk⟩
   have ej:(Y er).length=q:=List.length_ofFn;have eh:(Y et).length=q:=List.length_ofFn
   have a:=ec ⟨k,ej.symm▸hk⟩;have b:=ed ⟨k,eh.symm▸hk⟩;rw[List.getElem_ofFn] at a b
   exact a.symm.trans b
  rw[el,measure_biUnion_finset ei (fun g _=>yq _ _),measure_biUnion_finset ei (fun g _=>yq _ _)]
  refine Za rfl (fun g _=>?_)
  rw[eb μ hμs,eb ν hνs,eo]
 refine ext_of_generate_finite S eu ew (fun E hE=>?_) (by rw[measure_univ,measure_univ])
 obtain⟨I,f,rfl⟩:=hE;exact eg I f
private lemma qaP {P : zS} (hP : zA P) {μ ν : ZV (ℤ → Bool)} (hμ : Xj (Xp P) μ) (hν : Xj (Xp P) ν) :
 ν = μ := by
 have :XY μ:=hμ.1;have :XY ν:=hν.1;have Y:IsClosed (Xp P) :=(qL P hP.m_le (Ya hP) (Yb hP)).1
 refine qaY hν.2.2 hμ.2.2 (fun w=>?_)
 obtain⟨α,hα⟩:=qaw hP w;have h1:=y3 Y hν hα;have h2:=y3 Y hμ hα
 exact(toReal_eq_toReal_iff' (ZW ν _) (ZW μ _)).mp (h1.trans h2.symm)
private def qc (P : zS) (n : ℕ) : ℕ :=blockLen P n+elevOffset P n
private def qh (P : zS) (n j : ℕ) : ℕ :=j*qc P n+j*(j-1)/2
private lemma y8 (P : zS) (n : ℕ) : qh P n 0 = 0 := by simp[qh]
private lemma qdi (j : ℕ) : (j + 1) * j / 2 = j * (j - 1) / 2 + j := by
 have Y:=qbR (j+1);rw[Yh,ZL,qbR] at Y;exact Y.symm
private lemma yd (P : zS) (n j : ℕ) : qh P n (j + 1) = qh P n j + qc P n + j := by
 simp only[qh,Yh,qdi];ring
private lemma qn (P : zS)
 (hm : ∀ k, P.m k ≤ k) (Y : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k) (n : ℕ) :
 StrictMono (qh P n) := by
 refine Zq (fun j=>?_)
 rw[yd];have hp:0<qc P n :=Yw (qi P hm Y ha n) _;omega
private lemma qX (P : zS)
 (hm : ∀ k, P.m k ≤ k) (Y : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k) (n : ℕ) :
 qh P n (P.r n) + blockLen P n = blockLen P (n + 1) := by
 rw[q9 P hm Y ha n];simp only[qh,qc];ring
private lemma qcy (P : zS) (n j k a : ℕ) (ha : k * j + k * (k - 1) / 2 ≤ a) :
 qh P n j + a + k * qc P n = qh P n (j + k) + (a - (k * j + k * (k - 1) / 2)) := by
 have Y: ∀ m:ℕ,(j+m)*(j+m-1)/2=j*(j-1)/2+m*j+m*(m-1)/2:=by
  intro m
  induction m with
  | zero=>simp
  | succ m ih =>
   rw[show j+(m+1)=(j+m)+1 from by omega,Nat.add_sub_cancel,qdi,ih,Yh,qdi]
   ring
 simp only[qh,Y k];have eb:(j+k)*qc P n=j*qc P n+k*qc P n:=add_mul _ _ _;omega
private lemma qaH (P : zS) (hm : ∀ k, P.m k ≤ k) (Y : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k)
 (n : ℕ) {j : ℕ} (hj : j ≤ P.r n) :
 (((List.range j).map (fun i => dualBlockA P n ++ spacerWord P n i)).flatten).length =
  qh P n j := by
 have ec:=Y n;have eb:=ha n
 induction j with
 | zero=>simp[y8]
 | succ j ih =>
  rw[List.range_succ,List.map_append,List.flatten_append,List.length_append,
   ih (by omega),List.map_singleton,List.flatten_singleton,Z6,
   qag P hm Y ha n (by omega),yd]
  simp only[qc,blockLen];omega
private lemma qcp (P : zS) (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k)
 (n : ℕ) {j a : ℕ} (hj : j ≤ P.r n) (ed : a < blockLen P n) :
 (dualBlockA P (n + 1)).getD (qh P n j + a) false = (dualBlockA P n).getD a false := by
 have ef:=hr n;rw[yy P (hm n) (by omega)]
 rcases eq_or_lt_of_le hj with rfl | ee
 · have ec:=qaH P hm hr ha n le_rfl
   rw[List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),ec,Yi,←zK]
 · have Y:P.r n=j+1+(P.r n-j-1):=by omega
   conv_lhs=>rw[Y]
   rw[List.range_add,List.map_append,List.flatten_append,List.range_succ,
    List.map_append,List.flatten_append,List.map_singleton,List.flatten_singleton]
   have ec:=qaH P hm hr ha n (YT ee);have eb:a<(dualBlockA P n).length:=ed
   simp only[List.append_assoc,List.getD_eq_getElem?_getD]
   rw[List.getElem?_append_right (by omega),ec,Nat.add_sub_cancel_left,ZD eb]
private def yk (P : zS) (n : ℕ) : ℕ :=P.r n*elevOffset P n+P.r n*(P.r n-1)/2
private def qI (P : zS) (n j : ℕ) : ℕ :=j*elevOffset P n+j*(j-1)/2
private lemma yJ (P : zS) (n j : ℕ) : qI P n (j + 1) = qI P n j + (elevOffset P n + j) := by
 simp only[qI,Yh,qdi];ring
private def qK (P : zS) (n b : ℕ) : ℕ → (ℕ × ℕ) ⊕ ℕ
 | 0 => Sum.inl (P.r n, b - qh P n (P.r n))
 | k + 1 =>
  let j := P.r n - (k + 1)
  if b<qh P n j+blockLen P n then Sum.inl (j,b-qh P n j)
  else if b<qh P n (j+1) then Sum.inr (qI P n j+(b-(qh P n j+blockLen P n)))
  else qK P n b k
private def yu (P : zS) (n b : ℕ) : (ℕ × ℕ) ⊕ ℕ :=qK P n b (P.r n)
private lemma yS (P : zS) (hm : ∀ i, P.m i ≤ i) (hr : ∀ i, 2 ≤ P.r i) (ha : ∀ i, P.r i ≤ P.a i)
 (n b k : ℕ) (hk : k ≤ P.r n) (ee : qh P n (P.r n - k) ≤ b)
 (ei : b < blockLen P (n + 1)) :
 (match qK P n b k with
  | Sum.inl (j, a) =>
   P.r n - k ≤ j ∧ j ≤ P.r n ∧ a < blockLen P n ∧
   b = qh P n j + a
  | Sum.inr sp =>
   ∃ j s : ℕ, P.r n - k ≤ j ∧ j < P.r n ∧ s < elevOffset P n + j ∧
    b = qh P n j + blockLen P n + s ∧ sp = qI P n j + s) := by
 induction k with
 | zero =>
  simp only[Nat.sub_zero] at ee;have eh:=qX P hm hr ha n;simp only[qK]
  exact⟨le_rfl,le_rfl,by omega,by omega⟩
 | succ k ih =>
  have eg:P.r n-k=P.r n-(k+1)+1:=by omega
  simp only[qK];by_cases h1:b<qh P n (P.r n-(k+1))+blockLen P n
  · rw[if_pos h1];exact⟨le_rfl,by omega,by omega,by omega⟩
  · rw[if_neg h1];by_cases h2:b<qh P n (P.r n-(k+1)+1)
    · rw[if_pos h2];have ec:=yd P n (P.r n-(k+1));simp only[qc] at ec
      exact⟨P.r n-(k+1),b-(qh P n (P.r n-(k+1))+blockLen P n),
       le_rfl,by omega,by omega,by omega,rfl⟩
    · rw[if_neg h2];have Y:=ih (by omega) (by rw[eg];omega)
      cases hc:qK P n b k with
      | inl p =>
       rw[hc] at Y;exact⟨by omega,Y.2.1,Y.2.2.1,Y.2.2.2⟩
      | inr sp =>
       rw[hc] at Y;obtain⟨j',s,ed,eb,hs,hb,ef⟩:=Y;exact⟨j',s,by omega,eb,hs,hb,ef⟩
private lemma qdj (P : zS) (hm : ∀ i, P.m i ≤ i) (hr : ∀ i, 2 ≤ P.r i) (ha : ∀ i, P.r i ≤ P.a i)
 (n : ℕ) {j a : ℕ} (hj : j ≤ P.r n) (ef : a < blockLen P n) :
 yu P n (qh P n j + a) = Sum.inl (j, a) := by
 have ed:qh P n j+a<blockLen P (n+1):=by
  have eg:=qX P hm hr ha n;have ej:qh P n j≤qh P n (P.r n) :=(qn P hm hr ha n).monotone hj;omega
 have Y:=yS P hm hr ha n (qh P n j+a) (P.r n) le_rfl (by simp[y8]) ed
 unfold yu
 cases hc:qK P n (qh P n j+a) (P.r n) with
 | inl p =>
  rw[hc] at Y;rcases p with ⟨j',a'⟩;obtain⟨_,eh,ei,ee⟩:=Y;have eb:j=j':=by
   rcases WC j j' with h | rfl | h
   · have hs:=(qn P hm hr ha n).monotone (zf h);rw[yd] at hs;simp only[qc] at hs;omega
   · rfl
   · have hs:=(qn P hm hr ha n).monotone (zf h);rw[yd] at hs;simp only[qc] at hs;omega
  subst eb;have ec:a=a':=by omega
  subst ec;rfl
 | inr sp =>
  rw[hc] at Y;obtain⟨j',s,_,_,hs,ee,_⟩:=Y
  exfalso
  rcases WC j j' with h | rfl | h
  · have h1:=(qn P hm hr ha n).monotone (zf h);rw[yd] at h1;simp only[qc] at h1;omega
  · omega
  · have h1:=(qn P hm hr ha n).monotone (zf h);rw[yd] at h1;simp only[qc] at h1;omega
private lemma qc4 (P : zS) (hm : ∀ i, P.m i ≤ i) (hr : ∀ i, 2 ≤ P.r i) (ha : ∀ i, P.r i ≤ P.a i)
 (n : ℕ) {j s : ℕ} (hj : j < P.r n) (hs : s < elevOffset P n + j) :
 yu P n (qh P n j + blockLen P n + s) = Sum.inr (qI P n j + s) := by
 have ed:qh P n j+blockLen P n+s<qh P n (j+1):=by rw[yd];simp only[qc];omega
 have ee:qh P n j+blockLen P n+s<blockLen P (n+1):=by
  have eh:=qX P hm hr ha n
  have ek:qh P n (j+1)≤qh P n (P.r n) :=(qn P hm hr ha n).monotone (by omega)
  have hp:=qi P hm hr ha n;omega
 have Y:=yS P hm hr ha n (qh P n j+blockLen P n+s) (P.r n) le_rfl (by simp[y8]) ee
 unfold yu
 cases hc:qK P n (qh P n j+blockLen P n+s) (P.r n) with
 | inl p =>
  rw[hc] at Y;rcases p with ⟨j',a'⟩;obtain⟨_,_,ej,ec⟩:=Y
  exfalso
  rcases WC j j' with h | rfl | h
  · have h1:qh P n (j+1)≤qh P n j' :=(qn P hm hr ha n).monotone (by omega)
    omega
  · omega
  · have h1:qh P n (j'+1)≤qh P n j :=(qn P hm hr ha n).monotone (by omega)
    rw[yd] at h1;simp only[qc] at h1;omega
 | inr sp =>
  rw[hc] at Y;obtain⟨j',s',_,_,ei,ec,eg⟩:=Y;have eb:j=j':=by
   rcases WC j j' with h | rfl | h
   · have h1:qh P n (j+1)≤qh P n j' :=(qn P hm hr ha n).monotone (by omega)
     omega
   · rfl
   · have h1:qh P n (j'+1)≤qh P n j :=(qn P hm hr ha n).monotone (by omega)
     rw[yd] at h1;simp only[qc] at h1;omega
  subst eb;have ef:s=s':=by omega
  subst ef;rw[eg]
private lemma qbA (P : zS) (n sp : ℕ) (ec : sp < yk P n) :
 ∃ j s : ℕ, j < P.r n ∧ s < elevOffset P n + j ∧ sp = qI P n j + s := by
 have Y: ∀ r:ℕ,sp<qI P n r → ∃ j s:ℕ,j<r∧s<elevOffset P n+j∧sp=qI P n j+s:=by
  intro r hr
  induction r with
  | zero=>simp[qI] at hr
  | succ r ih =>
   by_cases eb:sp<qI P n r
   · obtain⟨j,s,hj,hs,ed⟩:=ih eb;exact⟨j,s,Nat.lt_succ_of_lt hj,hs,ed⟩
   · rw[yJ] at hr;exact⟨r,sp-qI P n r,ze r,by omega,by omega⟩
 exact Y (P.r n) ec
private noncomputable def qr (P : zS) (n : ℕ) : ℝ :=(∏ k∈range n,((P.r k+1:ℕ):ℝ))⁻¹
private noncomputable def qF (P : zS) (n : ℕ) : ℝ :=(blockLen P n:ℝ)*qr P n
private noncomputable def qv (P : zS) : ℕ → ℕ → ℝ
 | 0,_=>0
 | n+1,b =>
  match yu P n b with
  | Sum.inl (j,a)=>qv P n a+(j:ℝ)*qr P (n+1)
  | Sum.inr Y=>qF P n+(Y:ℝ)*qr P (n+1)
private noncomputable def qb (P : zS) (n a : ℕ) : Set ℝ :=Set.Ico (qv P n a) (qv P n a+qr P n)
private noncomputable def ql (P : zS) (n a j : ℕ) : Set ℝ :=qb P (n+1) (qh P n j+a)
private noncomputable def qq (P : zS) : ℝ :=⨆ n:ℕ,qF P n
private noncomputable def qa (P : zS) : ZV ℝ :=(ENNReal.ofReal (qq P))⁻¹ •
  volume.restrict (Set.Ico 0 (qq P))
private lemma qbT (P : zS) : qr P 0 = 1 := by simp[qr]
private lemma qS (P : zS) (n : ℕ) : 0 < qr P n := by
 unfold qr;exact inv_pos.mpr (prod_pos (fun k _=>by positivity))
private lemma qaf (P : zS) (n : ℕ) : qr P (n + 1) = qr P n / ((P.r n + 1 : ℕ) : ℝ) := by
 unfold qr;rw[Finset.prod_range_succ,mul_inv,div_eq_mul_inv]
private lemma qan (P : zS) (n : ℕ) : ((P.r n + 1 : ℕ) : ℝ) * qr P (n + 1) = qr P n := by
 rw[qaf,mul_div_cancel₀ _ (by positivity)]
private lemma qcz (P : zS) (hr : ∀ k, 2 ≤ P.r k) (n : ℕ) : qr P n ≤ (1 / 3 : ℝ) ^ n := by
 induction n with
 | zero=>simp[qbT]
 | succ n ih =>
  rw[qaf,pow_succ];have Y:(3:ℝ)≤((P.r n+1:ℕ):ℝ):=by
   exact_mod_cast (show 3≤P.r n+1 by have :=hr n;omega)
  calc
   qr P n/((P.r n+1:ℕ):ℝ)≤qr P n/3 :=W8 (YT (qS P n)) (by norm_num) Y
   _ = qr P n*(1/3):=by ring
   _ ≤ (1/3:ℝ)^n*(1/3):=Zp ih (by norm_num)
private lemma qar (P : zS) (Y : ∀ k, 2 ≤ P.r k) : Tendsto (qr P) atTop (nhds 0) :=
 YW (fun n=>YT (qS P n)) (qcz P Y) (WW (by norm_num) (by norm_num))
private lemma qcK (P : zS) : qF P 0 = 1 := by simp[qF,yi,qbT]
private lemma qb5 (P : zS)
 (hm : ∀ k, P.m k ≤ k) (Y : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k) (n : ℕ) :
 qF P (n + 1) = qF P n + (yk P n : ℝ) * qr P (n + 1) := by
 unfold qF;have h1:blockLen P (n+1)=(P.r n+1)*blockLen P n+yk P n:=by
  rw[q9 P hm Y ha n];unfold yk;ring
 rw[h1,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc,mul_comm (blockLen P n:ℝ),
  ← mul_assoc,qan,mul_comm]
private lemma qay (P : zS) (hm : ∀ k, P.m k ≤ k) (Y : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k) :
 Monotone (qF P) :=
 monotone_nat_of_le_succ (fun n=>by
  rw[qb5 P hm Y ha n]
  linarith [YQ (zz (yk P n)) (YT (qS P (n+1)))])
private lemma qbl (P : zS)
 (hm : ∀ k, P.m k ≤ k) (Y : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k) (n : ℕ) :
 1 ≤ qF P n := by
 rw[←qcK P];exact qay P hm Y ha (Nat.zero_le n)
private lemma qcA {P : zS} (hP : zA P) : BddAbove (Set.range (qF P)) := by
 let u:ℕ → ℝ:=fun k=>((elevOffset P k+P.r k:ℕ):ℝ)/(blockLen P k:ℝ)
 have ec: ∀ k,0≤u k:=fun _=>by positivity
 have eb: ∀ n,qF P n≤exp (∑ k∈range n,u k):=by
  intro n
  induction n with
  | zero=>simp[qcK]
  | succ n ih =>
   have ee:(yk P n:ℝ)≤((P.r n+1:ℕ):ℝ)*((elevOffset P n+P.r n:ℕ):ℝ):=by
    have ed:yk P n≤(P.r n+1)*(elevOffset P n+P.r n):=by
     unfold yk;have hd:P.r n*(P.r n-1)/2≤P.r n*P.r n :=(Zw _ _).trans (Z1 _ (Yt _ _));nlinarith
    exact_mod_cast ed
   have Y:0<qF P n :=ZQ zero_lt_one (qbl P hP.m_le (Ya hP) (Yb hP) n)
   have eg:(0:ℝ)<(blockLen P n:ℝ) :=Nat.cast_pos.mpr (qi P hP.m_le (Ya hP) (Yb hP) n)
   have ef:(yk P n:ℝ)*qr P (n+1)≤qF P n*u n:=by
    calc
     (yk P n:ℝ)*qr P (n+1)
       ≤ ((P.r n+1:ℕ):ℝ)*((elevOffset P n+P.r n:ℕ):ℝ)*qr P (n+1) :=Zp ee (YT (qS P (n+1)))
     _ = ((elevOffset P n+P.r n:ℕ):ℝ)*qr P n:=by rw[mul_right_comm,qan,mul_comm]
     _ = qF P n*u n:=by unfold qF u;field_simp
   calc
    qF P (n+1)=qF P n+(yk P n:ℝ)*qr P (n+1) :=qb5 P hP.m_le (Ya hP) (Yb hP) n
    _ ≤ qF P n*(1+u n):=by linarith
    _ ≤ qF P n*exp (u n) :=Zo (by linarith [Real.add_one_le_exp (u n)]) (YT Y)
    _ ≤ exp (∑ k∈range n,u k)*exp (u n) :=Zp ih (YT (Wt _))
    _ = exp (∑ k∈range (n+1),u k):=by rw[ZL,exp_add]
 refine⟨exp (∑' k,u k),?_⟩
 rintro _ ⟨n,rfl⟩;exact(eb n).trans (exp_le_exp.mpr ((Yg hP).sum_le_tsum (range n) (fun k _=>ec k)))
private lemma yW {P : zS} (Y : zA P) (n : ℕ) : qF P n ≤ qq P :=le_ciSup (qcA Y) n
private lemma qdq {P : zS} (Y : zA P) : 1 ≤ qq P :=ZP (qbl P Y.m_le (Ya Y) (Yb Y) 0) (yW Y 0)
private lemma yH {P : zS} (Y : zA P) : 0 < qq P :=ZQ zero_lt_one (qdq Y)
private lemma qaV {P : zS} (Y : zA P) : Tendsto (qF P) atTop (nhds (qq P)) :=
 tendsto_atTop_ciSup (qay P Y.m_le (Ya Y) (Yb Y)) (qcA Y)
private lemma qba {P : zS} (hP : zA P) :
 (⋃ n : ℕ, Set.Ico (0 : ℝ) (qF P n)) = Set.Ico 0 (qq P) := by
 ext x;simp only[ZN,Set.mem_Ico];constructor
 · rintro⟨n,hx0,hxn⟩;exact⟨hx0,ZQ hxn (yW hP n)⟩
 · rintro⟨hx0,hxL⟩;have Y:=(qaV hP).eventually (Ioi_mem_nhds hxL);obtain⟨n,hn⟩:=Y.exists
   exact⟨n,hx0,hn⟩
private lemma qca (u w : ℝ) (hw : 0 < w) (m : ℕ) :
 (⋃ j ∈ range m, Set.Ico (u + (j : ℝ) * w) (u + ((j + 1 : ℕ) : ℝ) * w)) =
  Set.Ico u (u + (m : ℝ) * w) := by
 induction m with
 | zero=>simp
 | succ m ih =>
  have Y:(⋃ j∈range (m+1),Set.Ico (u+(j:ℝ)*w) (u+((j+1:ℕ):ℝ)*w)) =
   (⋃ j∈range m,Set.Ico (u+(j:ℝ)*w) (u+((j+1:ℕ):ℝ)*w))∪Set.Ico (u+(m:ℝ)*w) (u+((m+1:ℕ):ℝ)*w):=by
   ext x;simp only[ZN,Set.mem_union,Z8];constructor
   · rintro⟨i,hi,hx⟩;rcases eq_or_lt_of_le (Vi.mp hi) with rfl | ed
     · exact Or.inr hx
     · exact Or.inl ⟨i,ed,hx⟩
   · rintro (⟨i,hi,hx⟩ | hx)
     · exact⟨i,Nat.lt_succ_of_lt hi,hx⟩
     · exact⟨m,ze m,hx⟩
  rw[Y,ih];have ec:u≤u+(m:ℝ)*w:=by linarith [YQ (zz m) (YT hw)]
  have eb:u+(m:ℝ)*w≤u+((m+1:ℕ):ℝ)*w:=by push_cast;linarith
  exact Set.Ico_union_Ico_eq_Ico ec eb
private lemma qbm (u w : ℝ) (hw : 0 < w) {i j : ℕ} (ed : i ≠ j) :
 Disjoint (Set.Ico (u + (i : ℝ) * w) (u + ((i + 1 : ℕ) : ℝ) * w))
  (Set.Ico (u + (j : ℝ) * w) (u + ((j + 1 : ℕ) : ℝ) * w)) := by
 refine X1.mpr (fun x eb Y=>?_)
 rcases lt_or_gt_of_ne ed with h | h
 · have ec:((i+1:ℕ):ℝ)≤(j:ℝ):=by exact_mod_cast zf h
   nlinarith [eb.2,Y.1]
 · have ec:((j+1:ℕ):ℝ)≤(i:ℝ):=by exact_mod_cast zf h
   nlinarith [Y.2,eb.1]
private lemma qal (P : zS) (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k)
 (n : ℕ) {j a : ℕ} (hj : j ≤ P.r n) (Y : a < blockLen P n) :
 qv P (n + 1) (qh P n j + a) = qv P n a + (j : ℝ) * qr P (n + 1) := by
 simp only[qv,qdj P hm hr ha n hj Y]
private lemma y9 (P : zS) (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k)
 (n : ℕ) {j a : ℕ} (hj : j ≤ P.r n) (Y : a < blockLen P n) :
 ql P n a j = Set.Ico (qv P n a + (j : ℝ) * qr P (n + 1))
   (qv P n a + ((j + 1 : ℕ) : ℝ) * qr P (n + 1)) := by
 unfold ql qb;rw[qal P hm hr ha n hj Y];congr 1;push_cast;ring
private lemma qC (P : zS) (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k)
 (n : ℕ) {a : ℕ} (Y : a < blockLen P n) :
 qb P n a = ⋃ j ∈ range (P.r n + 1), ql P n a j := by
 have eb:(⋃ j∈range (P.r n+1),ql P n a j) = ⋃ j∈range (P.r n+1),Set.Ico (qv P n a+(j:ℝ)*qr P (n+1))
    (qv P n a+((j+1:ℕ):ℝ)*qr P (n+1)):=by
  refine Set.iUnion₂_congr (fun j hj =>y9 P hm hr ha n (Vi.mp (Z8.mp hj)) Y)
 rw[eb,qca _ _ (qS P (n+1)),qan]
 rfl
private lemma qN (P : zS) (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k)
 (n : ℕ) {j a : ℕ} (hj : j ≤ P.r n) (Y : a < blockLen P n) :
 ql P n a j ⊆ qb P n a := by
 rw[qC P hm hr ha n Y];exact subset_biUnion_of_mem (Z8.mpr (Nat.lt_succ_of_le hj))
private lemma qz (P : zS)
 (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k) (n : ℕ) :
 (⋃ a ∈ range (blockLen P n), qb P n a) = Set.Ico 0 (qF P n) ∧
  XX (↑(↑(range (blockLen P n))) : Set ℕ) (qb P n) := by
 induction n with
 | zero =>
  simp only[yi,qcK,range_one,coe_singleton,pairwiseDisjoint_singleton,and_true];simp[qb,qv,qbT]
 | succ n ih =>
  have ev:=qS P (n+1);have eT:0≤qF P n :=ZP zero_le_one (qbl P hm hr ha n)
  have ej: ∀{a},a<blockLen P n → qb P n a⊆Set.Ico 0 (qF P n):=by
   intro a eu;rw[←ih.1];exact subset_biUnion_of_mem (Z8.mpr eu)
  constructor
  · apply Set.Subset.antisymm
    · intro x hx;simp only[ZN,Z8] at hx;obtain⟨b,hb,hxb⟩:=hx
      have en:=yS P hm hr ha n b (P.r n) le_rfl (by simp[y8]) hb
      cases hc:yu P n b with
      | inl p =>
       rcases p with ⟨j,a⟩;change qK P n b (P.r n)=_ at hc;rw[hc] at en;obtain⟨_,hj,eu,rfl⟩:=en
       have eI:x∈qb P n a :=qN P hm hr ha n hj eu hxb;have ex:=ej eu eI
       exact⟨ex.1,ZQ ex.2 (qay P hm hr ha (Yu n))⟩
      | inr sp =>
       change qK P n b (P.r n)=_ at hc;rw[hc] at en;obtain⟨j,s,_,hj,hs,_,rfl⟩:=en
       have eC:qI P n j+s<yk P n:=by
        have h1:qI P n (j+1)≤qI P n (P.r n) :=monotone_nat_of_le_succ (fun i=>by rw[yJ];omega)
          (zf hj)
        rw[yJ] at h1;have h2:qI P n (P.r n)=yk P n:=rfl;omega
       unfold qb at hxb;have er:qv P (n+1) b=qF P n+((qI P n j+s:ℕ):ℝ)*qr P (n+1):=by
        simp only[qv,yu,hc]
       rw[er] at hxb;rw[qb5 P hm hr ha n];have eW:((qI P n j+s:ℕ):ℝ)+1≤(yk P n:ℝ):=by
        exact_mod_cast zf eC
       refine⟨by nlinarith [hxb.1],by nlinarith [hxb.2]⟩
    · intro x hx;rw[qb5 P hm hr ha n] at hx;by_cases et:x<qF P n
      · have eL:x∈Set.Ico 0 (qF P n):=⟨hx.1,et⟩;rw[←ih.1] at eL;simp only[ZN,Z8] at eL
        obtain⟨a,eu,eK⟩:=eL;rw[qC P hm hr ha n eu] at eK;simp only[ZN,Z8] at eK;obtain⟨j,hj,eX⟩:=eK
        have hb:qh P n j+a<blockLen P (n+1):=by
         have eP:=qX P hm hr ha n;have eW:=(qn P hm hr ha n).monotone (by omega:j≤P.r n)
         omega
        exact mem_biUnion (Z8.mpr hb) eX
      · have ez:x∈Set.Ico (qF P n)
         (qF P n+(yk P n:ℝ)*qr P (n+1)) :=
         ⟨le_of_not_gt et,hx.2⟩
        rw[←qca _ _ ev] at ez;simp only[ZN,Z8] at ez;obtain⟨sp,eZ,ey⟩:=ez
        obtain⟨j,s,hj,hs,rfl⟩:=qbA P n sp eZ;set b:=qh P n j+blockLen P n+s
        have hb:b<blockLen P (n+1):=by
         have eP:=qX P hm hr ha n
         have h1:qh P n (j+1)≤qh P n (P.r n) :=(qn P hm hr ha n).monotone (by omega)
         have eY:=yd P n j;simp only[qc] at eY;have hp:=qi P hm hr ha n;omega
        refine mem_biUnion (Z8.mpr hb) ?_
        unfold qb;have er:qv P (n+1) b=qF P n+((qI P n j+s:ℕ):ℝ)*qr P (n+1):=by
         simp only[qv,qc4 P hm hr ha n hj hs,b]
        rw[er];refine⟨ey.1,ZQ ey.2 (le_of_eq (by push_cast;ring))⟩
  · intro ec eH eb eG eN;have eA:ec<blockLen P (n+1):=Z8.mp (ZK.mp eH)
    have eB:eb<blockLen P (n+1):=Z8.mp (ZK.mp eG)
    have ed:=yS P hm hr ha n ec (P.r n) le_rfl (by simp[y8]) eA
    have ee:=yS P hm hr ha n eb (P.r n) le_rfl (by simp[y8]) eB
    cases hc₁:yu P n ec <;> cases hc₂:yu P n eb
    · rename_i p₁ ew
      rcases p₁ with ⟨eg,es⟩;rcases ew with ⟨ef,eE⟩;change qK P n ec (P.r n)=_ at hc₁
      change qK P n eb (P.r n)=_ at hc₂;rw[hc₁] at ed;rw[hc₂] at ee;obtain⟨_,el,Y,rfl⟩:=ed
      obtain⟨_,eo,ei,rfl⟩:=ee;by_cases eO:es=eE
      · subst eO;have eF:eg≠ef:=fun h=>eN (by rw[h])
        change Disjoint (ql P n es eg) (ql P n es ef);rw[y9 P hm hr ha n el Y,y9 P hm hr ha n eo Y]
        exact qbm _ _ ev eF
      · exact(ih.2 (ZK.mpr (Z8.mpr Y)) (ZK.mpr (Z8.mpr ei)) eO).mono
         (qN P hm hr ha n el Y)
         (qN P hm hr ha n eo ei)
    · rename_i p₁ ek
      rcases p₁ with ⟨eg,es⟩;change qK P n ec (P.r n)=_ at hc₁;rw[hc₁] at ed;obtain⟨_,el,Y,rfl⟩:=ed
      refine X1.mpr (fun x hx₁ hx₂=>?_)
      have h1:x<qF P n :=(ej Y (qN P hm hr ha n el Y hx₁)).2;unfold qb at hx₂
      have er:qv P (n+1) eb=qF P n+(ek:ℝ)*qr P (n+1):=by unfold qv;rw[hc₂]
      rw[er] at hx₂;linarith [hx₂.1,YQ (zz ek) (YT ev)]
    · rename_i eh ew
      rcases ew with ⟨ef,eE⟩;change qK P n eb (P.r n)=_ at hc₂;rw[hc₂] at ee;obtain⟨_,eo,ei,rfl⟩:=ee
      refine X1.mpr (fun x hx₁ hx₂=>?_)
      have h2:x<qF P n :=(ej ei (qN P hm hr ha n eo ei hx₂)).2;unfold qb at hx₁
      have er:qv P (n+1) ec=qF P n+(eh:ℝ)*qr P (n+1):=by unfold qv;rw[hc₁]
      rw[er] at hx₁;linarith [hx₁.1,YQ (zz eh) (YT ev)]
    · rename_i eh ek
      change qK P n ec (P.r n)=_ at hc₁;change qK P n eb (P.r n)=_ at hc₂
      rw[hc₁] at ed;rw[hc₂] at ee;have eD:eh≠ek:=by
       intro h;subst h;obtain⟨eg,e0,_,_,eU,eQ,eR⟩:=ed;obtain⟨ef,e3,_,_,eV,eM,eS⟩:=ee
       have eF:eg=ef:=by
        rcases WC eg ef with et | rfl | et
        · have eJ:qI P n (eg+1)≤qI P n ef :=monotone_nat_of_le_succ (fun i=>by rw[yJ];omega) (zf et)
          rw[yJ] at eJ;omega
        · rfl
        · have eJ:qI P n (ef+1)≤qI P n eg :=monotone_nat_of_le_succ (fun i=>by rw[yJ];omega) (zf et)
          rw[yJ] at eJ;omega
       subst eF;exact eN (by omega)
      change Disjoint (qb P (n+1) ec) (qb P (n+1) eb)
      have hll₁:qv P (n+1) ec=qF P n+(eh:ℝ)*qr P (n+1):=by unfold qv yu;rw[hc₁]
      have hll₂:qv P (n+1) eb=qF P n+(ek:ℝ)*qr P (n+1):=by unfold qv yu;rw[hc₂]
      unfold qb;rw[hll₁,hll₂];convert qbm (qF P n) (qr P (n+1)) ev eD using 2
      · push_cast;ring
      · push_cast;ring
private lemma y0 (P : zS)
 (hm : ∀ k, P.m k ≤ k) (Y : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k) (n : ℕ) :
 qv P n 0 = 0 := by
 induction n with
 | zero=>rfl
 | succ n ih =>
  have h:=qal P hm Y ha n (j:=0) (a:=0) (Nat.zero_le _) (qi P hm Y ha n)
  simp only[y8,Nat.cast_zero,zero_mul,add_zero] at h;rw[h,ih]
private lemma qB {P : zS} (Y : zA P) (n : ℕ) {a : ℕ} (ha : a < blockLen P n) :
 qb P n a ⊆ Set.Ico 0 (qq P) := by
 intro x hx;have h1:x∈Set.Ico 0 (qF P n):=by
  rw[←(qz P Y.m_le (Ya Y) (Yb Y) n).1];exact mem_biUnion (Z8.mpr ha) hx
 exact⟨h1.1,ZQ h1.2 (yW Y n)⟩
private lemma qA (P : zS) (n a : ℕ) : zi (qb P n a) :=Xh
private lemma qo {P : zS} (hP : zA P) : XY (qa P) := by
 refine⟨?_⟩
 unfold qa;have Y:=yH hP
 rw[MeasureTheory.Measure.smul_apply,MeasureTheory.Measure.restrict_apply_univ,
  volume_Ico,sub_zero,smul_eq_mul,
  ENNReal.inv_mul_cancel (Xv.mpr Y).ne' Xx]
private lemma qY {P : zS} {E : Set ℝ} (Y : E ⊆ Set.Ico 0 (qq P)) :
 qa P E = (ENNReal.ofReal (qq P))⁻¹ * volume E := by
 unfold qa;rw[MeasureTheory.Measure.smul_apply,smul_eq_mul,ZY Xh,inter_eq_left.mpr Y]
private lemma qm {P : zS} (hP : zA P) (n : ℕ) {a : ℕ} (ha : a < blockLen P n) :
 (qa P).real (qb P n a) = qr P n / qq P := by
 have Y:=yH hP;have hw:=qS P n
 rw[MeasureTheory.measureReal_def,qY (qB hP n ha),qb,volume_Ico,add_sub_cancel_left,
  ← ofReal_inv_of_pos Y,←WY (YS.mpr Y.le),
  zh (by positivity),inv_mul_eq_div]
private lemma ys {P : zS} (Y : zA P) (n : ℕ) {a : ℕ} (ha : a < blockLen P n) :
 (qa P).real (qb P n a) ≤ 1 / (blockLen P n : ℝ) := by
 rw[qm Y n ha];have hL:=yH Y
 have eb:(0:ℝ)<(blockLen P n:ℝ) :=Nat.cast_pos.mpr (qi P Y.m_le (Ya Y) (Yb Y) n)
 rw[zp hL eb,one_mul,mul_comm];exact yW Y n
private lemma q0 {P : zS} (Y : zA P) (n : ℕ) {a j : ℕ} (ha : a < blockLen P n) (hj : j ≤ P.r n) :
 (qa P).real (ql P n a j) = (qa P).real (qb P n a) / ((P.r n + 1 : ℕ) : ℝ) := by
 have hb:qh P n j+a<blockLen P (n+1):=by
  have eb:=qX P Y.m_le (Ya Y) (Yb Y) n;have ec:=(qn P Y.m_le (Ya Y) (Yb Y) n).monotone hj;omega
 unfold ql;rw[qm Y (n+1) hb,qm Y n ha,qaf,div_right_comm]
private def yK (P : zS) (N : ℕ) (B : Set ℝ) : Prop :=
 ∃ S:Finset ℕ,(∀ a∈S,a<blockLen P N)∧B = ⋃ a∈S,qb P N a
private lemma yL {P : zS} {N : ℕ} {B : Set ℝ} (Y : yK P N B) : zi B := by
 obtain⟨S,_,rfl⟩:=Y;exact S.measurableSet_biUnion (fun a _=>qA P N a)
private lemma qbn {P : zS} (hP : zA P) {N n : ℕ} (ec : N ≤ n) {B : Set ℝ} (hB : yK P N B) :
 yK P n B := by
 induction n with
 | zero=>cases Nat.eq_zero_of_le_zero ec;exact hB
 | succ n ih =>
  rcases eq_or_lt_of_le ec with rfl | eg
  · exact hB
  · obtain⟨S,hS,rfl⟩:=ih (by omega)
    let S':Finset ℕ:=S.biUnion (fun a =>(range (P.r n+1)).image (fun j=>qh P n j+a))
    refine⟨S',?_,?_⟩
    · intro b hb;simp only[S',XH,XG,Z8] at hb;obtain⟨a,Y,j,hj,rfl⟩:=hb;have ee:=hS a Y
      have ed:=qX P hP.m_le (Ya hP) (Yb hP) n
      have ef:=(qn P hP.m_le (Ya hP) (Yb hP) n).monotone (by omega:j≤P.r n)
      omega
    · ext x;simp only[S',ZN,XH,XG,Z8];constructor
      · rintro⟨a,Y,hxa⟩;rw[qC P hP.m_le (Ya hP) (Yb hP) n (hS a Y)] at hxa;simp only[ZN,Z8] at hxa
        obtain⟨j,hj,eb⟩:=hxa;exact⟨qh P n j+a,⟨a,Y,j,hj,rfl⟩,eb⟩
      · rintro⟨_,⟨a,Y,j,hj,rfl⟩,eb⟩;exact⟨a,Y,qN P hP.m_le (Ya hP) (Yb hP) n (by omega) (hS a Y) eb⟩
private lemma qbU {P : zS} (hP : zA P) {N n : ℕ} (ed : N ≤ n) {B : Set ℝ} (hB : yK P N B)
 {a : ℕ} (ha : a < blockLen P n) :
 qb P n a ⊆ B ∨ Disjoint (qb P n a) B := by
 obtain⟨S,hS,rfl⟩:=qbn hP ed hB;by_cases Y:a∈S
 · exact Or.inl (subset_biUnion_of_mem Y)
 · right
   refine X1.mpr (fun x ee ec=>?_)
   simp only[ZN] at ec;obtain⟨b,eb,eh⟩:=ec;have eg:a≠b:=fun h=>Y (h▸eb)
   have ef:=(qz P hP.m_le (Ya hP) (Yb hP) n).2
    (ZK.mpr (Z8.mpr ha))
    (ZK.mpr (Z8.mpr (hS b eb))) eg
   exact X1.mp ef ee eh
private lemma qdr {P : zS} (hP : zA P) {N n : ℕ} (ee : N ≤ n) {B : Set ℝ} (hB : yK P N B)
 {a j : ℕ} (ha : a < blockLen P n) (hj : j ≤ P.r n) :
 (qa P).real (ql P n a j ∩ B) - (qa P).real (ql P n a j) * (qa P).real B =
  (((P.r n + 1 : ℕ) : ℝ)⁻¹) * ((qa P).real (qb P n a ∩ B) -
    (qa P).real (qb P n a) * (qa P).real B) := by
 have ec:=qN P hP.m_le (Ya hP) (Yb hP) n hj ha;have Y:=q0 hP n ha hj
 rcases qbU hP ee hB ha with ed | eb
 · rw[inter_eq_left.mpr (ec.trans ed),inter_eq_left.mpr ed,Y];ring
 · have h1:ql P n a j∩B = ∅ :=disjoint_iff_inter_eq_empty.mp (eb.mono_left ec)
   have h2:qb P n a∩B = ∅:=disjoint_iff_inter_eq_empty.mp eb;rw[h1,h2,measureReal_empty,Y];ring
private lemma yP {P : zS} (hP : zA P) {A : Set ℝ} (hA : zi A) {ε : ℝ} (hε : 0 < ε) :
 ∃ (N : ℕ) (B : Set ℝ), yK P N B ∧ (qa P).real (symmDiff A B) < ε := by
 open scoped Classical in
 have :=qo hP;have hL:=yH hP;set Y:Set ℝ:=A∩Set.Ico 0 (qq P);have eb:zi Y:=hA.inter Xh
 have eg:volume Y ≠ ⊤ :=ne_of_lt (ZR (Zi Z9) (by rw[volume_Ico];exact ofReal_lt_top))
 have hδ : 0 < ε * qq P/2:=by positivity
 obtain⟨U,er,eo,en⟩ :=eb.exists_isOpen_sdiff_lt eg (Xv.mpr hδ).ne'
 let S:ℕ → Finset ℕ:=fun n =>(range (blockLen P n)).filter (fun a=>qb P n a⊆U)
 let V:ℕ → Set ℝ:=fun n=>⋃ a∈S n,qb P n a
 have el: ∀ n,zi (V n) :=fun n=>(S n).measurableSet_biUnion (fun a _=>qA P n a)
 have ek:Monotone V:=by
  refine monotone_nat_of_le_succ (fun n x hx=>?_)
  simp only[V,S,ZN,ZJ,Z8] at hx ⊢;obtain⟨a,⟨ha,haU⟩,hxa⟩:=hx
  rw[qC P hP.m_le (Ya hP) (Yb hP) n ha] at hxa;simp only[ZN,Z8] at hxa;obtain⟨j,hj,eE⟩:=hxa
  have es:j≤P.r n:=by omega
  have eA:=qN P hP.m_le (Ya hP) (Yb hP) n es ha;have hb:qh P n j+a<blockLen P (n+1):=by
   have eI:=qX P hP.m_le (Ya hP) (Yb hP) n;have eL:=(qn P hP.m_le (Ya hP) (Yb hP) n).monotone es
   omega
  exact⟨qh P n j+a,⟨hb,eA.trans haU⟩,eE⟩
 have ei: ∀ n,V n⊆U:=by
  intro n x hx;simp only[V,S,ZN,ZJ] at hx;obtain⟨a,⟨_,haU⟩,hxa⟩:=hx;exact haU hxa
 have ef: ∀ n,V n⊆Set.Ico 0 (qq P):=by
  intro n x hx;simp only[V,S,ZN,ZJ,Z8] at hx;obtain⟨a,⟨ha,_⟩,hxa⟩:=hx;exact qB hP n ha hxa
 have ec:Y ⊆ ⋃ n:ℕ,V n:=by
  intro x hx;have eF:x∈U:=er hx;obtain⟨r,hr,ev⟩:=Metric.isOpen_iff.mp eo x eF
  have eG:x ∈ ⋃ n,Set.Ico 0 (qF P n):=by rw[qba hP];exact hx.2
  obtain⟨ez,eh⟩:=ZN.mp eG;obtain⟨ey,eu⟩:=((qar P (Ya hP)).eventually (X9 hr)).exists
  set n:=max ez ey;have eJ:qr P n<r:=by
   have eB:Antitone (qr P):=antitone_nat_of_succ_le (fun k=>by
    rw[qaf]
    exact div_le_self (YT (qS P k)) (by exact_mod_cast (show 1≤P.r k+1 by omega)))
   exact ZR (eB (ZT _ _)) eu
  have et:x∈Set.Ico 0 (qF P n) :=⟨eh.1,ZQ eh.2 (qay P hP.m_le (Ya hP) (Yb hP) (ZS _ _))⟩
  rw[←(qz P hP.m_le (Ya hP) (Yb hP) n).1] at et;simp only[ZN,Z8] at et;obtain⟨a,ha,hxa⟩:=et
  refine ZN.mpr ⟨n,mem_biUnion (ZJ.mpr ⟨Z8.mpr ha,fun y hy=>ev ?_⟩) hxa⟩
  rw[Metric.mem_ball,Z5,abs_lt];unfold qb at hxa hy
  exact⟨by linarith [hxa.1,hxa.2,hy.1,hy.2],by linarith [hxa.1,hxa.2,hy.1,hy.2]⟩
 have ed:Tendsto (fun n=>qa P (Y∩V n))
  atTop (nhds (qa P Y)):=by
  have eC:(⋃ n,Y∩V n)=Y:=by rw[←inter_iUnion,inter_eq_left.mpr ec]
  have ht:=tendsto_measure_iUnion_atTop
   (μ:=qa P) (s:=fun n=>Y∩V n)
   (fun i j eH=>inter_subset_inter_right Y (ek eH))
  rwa[eC] at ht
 have ee:Tendsto (fun n=>(qa P).real (Y\V n))
  atTop (nhds 0):=by
  have h1: ∀ n,(qa P).real (Y\V n)=(qa P).real Y-(qa P).real (Y∩V n):=by
   intro n;have hu:(Y∩V n)∪(Y\V n)=Y:=inter_union_sdiff Y (V n)
   have hd:Disjoint (Y∩V n) (Y\V n):=X1.mpr (fun _ h1 h2=>h2.2 h1.2)
   have hm:=Y9 hd (eb.diff (el n)) (ZW (qa P) _) (ZW (qa P) _);rw[hu] at hm;linarith
  simp_rw[h1]
  have eD:Tendsto (fun n=>(qa P).real (Y∩V n))
   atTop (nhds ((qa P).real Y)):=by
   simp only[Zg];exact(tendsto_toReal (ZW _ _)).comp ed
  simpa using (tendsto_const_nhds (x:=(qa P).real Y)).sub eD
 obtain⟨N,hN⟩:=(ee.eventually (X9 (YV hε))).exists
 refine⟨N,V N,⟨S N,fun a ha=>Z8.mp (ZJ.mp ha).1,rfl⟩,?_⟩
 have ej:qa P (symmDiff A (V N))=qa P (symmDiff Y (V N)):=by
  unfold qa;rw[MeasureTheory.Measure.smul_apply,MeasureTheory.Measure.smul_apply,ZY Xh,ZY Xh]
  congr 2;ext y;simp only[Y,XR,Set.mem_symmDiff];constructor
  · rintro⟨(hyA | hyV),hyI⟩
    · exact⟨Or.inl ⟨⟨hyA.1,hyI⟩,hyA.2⟩,hyI⟩
    · exact⟨Or.inr ⟨hyV.1,fun h=>hyV.2 h.1⟩,hyI⟩
  · rintro⟨(hyA | hyV),hyI⟩
    · exact⟨Or.inl ⟨hyA.1.1,hyA.2⟩,hyI⟩
    · exact⟨Or.inr ⟨hyV.1,fun h=>hyV.2 ⟨h,hyI⟩⟩,hyI⟩
 have eK:(qa P).real (V N\Y) ≤ ε / 2:=by
  have ew:V N\Y⊆Set.Ico 0 (qq P):=sdiff_subset.trans (ef N)
  have ex:V N\Y⊆U\Y:=sdiff_subset_sdiff_left (ei N);have hm:qa P (V N\Y)≤ENNReal.ofReal (ε / 2):=by
   rw[qY ew]
   calc
    (ENNReal.ofReal (qq P))⁻¹ * volume (V N\Y)
      ≤ (ENNReal.ofReal (qq P))⁻¹ * ENNReal.ofReal (ε * qq P/2) :=
       mul_le_mul_right ((Zi ex).trans (YT en.2)) (ENNReal.ofReal (qq P))⁻¹
    _ = ENNReal.ofReal (ε / 2):=by rw[←ofReal_inv_of_pos hL,←WY (YS.mpr hL.le)];congr 1;field_simp
  rw[Zg];exact(toReal_mono Xx hm).trans (le_of_eq (zh (by positivity)))
 rw[MeasureTheory.measureReal_def,ej,←MeasureTheory.measureReal_def,symmDiff_def]
 calc
  (qa P).real ((Y\V N)∪(V N\Y))≤(qa P).real (Y\V N)+(qa P).real (V N\Y) :=Y7 _ _
  _ < ε / 2 + ε / 2:=by linarith
  _ = ε:=add_halves ε
private lemma yE {P : zS} (hP : zA P) {x : ℝ} (hx : x ∈ Set.Ico 0 (qq P)) :
 ∃ n a : ℕ, a + 1 < blockLen P n ∧ x ∈ qb P n a := by
 have et:x ∈ ⋃ n,Set.Ico 0 (qF P n):=by rw[qba hP];exact hx
 obtain⟨Y,ed⟩:=ZN.mp et;rw[←(qz P hP.m_le (Ya hP) (Yb hP) Y).1] at ed;simp only[ZN,Z8] at ed
 obtain⟨eb,ej,ec⟩:=ed;by_cases es:eb+1<blockLen P Y
 · exact⟨Y,eb,es,ec⟩
 · have ee:eb=blockLen P Y-1:=by omega
   have el:0<qv P Y eb+qr P Y-x:=sub_pos.mpr ec.2
   obtain⟨en,eh⟩:=((qar P (Ya hP)).eventually (X9 el)).exists;set n:=max Y en
   have ew:qr P n<qv P Y eb+qr P Y-x:=by
    have er:Antitone (qr P):=antitone_nat_of_succ_le (fun k=>by
     rw[qaf]
     exact div_le_self (YT (qS P k)) (by exact_mod_cast (show 1≤P.r k+1 by omega)))
    exact ZR (er (ZT _ _)) eh
   have ef: ∀ k,Y≤k → qv P k (blockLen P k-1)+qr P k=qv P Y eb+qr P Y:=by
    intro k hk
    induction k with
    | zero =>
     cases Nat.eq_zero_of_le_zero hk
     rw[ee]
    | succ k ih =>
     rcases eq_or_lt_of_le hk with rfl | ev
     · rw[ee]
     · have eu:Y≤k:=by omega
       have ey:=qi P hP.m_le (Ya hP) (Yb hP) k
       have ek:blockLen P (k+1)-1=qh P k (P.r k)+(blockLen P k-1):=by
        have :=qX P hP.m_le (Ya hP) (Yb hP) k;omega
       rw[ek,qal P hP.m_le (Ya hP) (Yb hP) k le_rfl (by omega),
        add_assoc,show (P.r k:ℝ)*qr P (k+1)+qr P (k+1) =
         ((P.r k+1:ℕ):ℝ)*qr P (k+1) from by push_cast;ring,
        qan,ih eu]
   have ei:x∈Set.Ico 0 (qF P n):=by
    have eg:x∈Set.Ico 0 (qF P Y):=by
     rw[←(qz P hP.m_le (Ya hP) (Yb hP) Y).1];exact mem_biUnion (Z8.mpr ej) ec
    exact⟨hx.1,ZQ eg.2 (qay P hP.m_le (Ya hP) (Yb hP) (ZS _ _))⟩
   rw[←(qz P hP.m_le (Ya hP) (Yb hP) n).1] at ei;simp only[ZN,Z8] at ei;obtain⟨b,hb,hxb⟩:=ei
   refine⟨n,b,?_,hxb⟩
   by_contra ex;have eo:b=blockLen P n-1:=by omega
   subst eo;have hr:=ef n (ZS _ _);unfold qb at hxb;linarith [hxb.1]
private lemma qaj {P : zS} (Y : zA P) {y : ℝ} (hy : y ∈ Set.Ico 0 (qq P)) (ei : y ≠ 0) :
 ∃ n a : ℕ, a + 1 < blockLen P n ∧ y ∈ qb P n (a + 1) := by
 have ec:0<y:=lt_of_le_of_ne hy.1 ei.symm;have eh:y ∈ ⋃ n,Set.Ico 0 (qF P n):=by rw[qba Y];exact hy
 obtain⟨ef,eb⟩:=ZN.mp eh;obtain⟨eg,ed⟩:=((qar P (Ya Y)).eventually (X9 ec)).exists;set n:=max ef eg
 have ek:qr P n<y:=by
  have ej:Antitone (qr P):=antitone_nat_of_succ_le (fun k=>by
   rw[qaf]
   exact div_le_self (YT (qS P k)) (by exact_mod_cast (show 1≤P.r k+1 by omega)))
  exact ZR (ej (ZT _ _)) ed
 have ee:y∈Set.Ico 0 (qF P n) :=⟨hy.1,ZQ eb.2 (qay P Y.m_le (Ya Y) (Yb Y) (ZS _ _))⟩
 rw[←(qz P Y.m_le (Ya Y) (Yb Y) n).1] at ee;simp only[ZN,Z8] at ee;obtain⟨b,hb,hyb⟩:=ee
 rcases b with _ | a
 · unfold qb at hyb;rw[y0 P Y.m_le (Ya Y) (Yb Y) n,zero_add] at hyb;linarith [hyb.2]
 · exact⟨n,a,hb,hyb⟩
private noncomputable def qd (P : zS) (x : ℝ) : ℝ :=
 open scoped Classical in
 if h:∃ n a:ℕ,a+1<blockLen P n∧x∈qb P n a then
  let n:=Nat.find h;let a:=Nat.find (YF h)
  x-qv P n a+qv P n (a+1)
 else x
private noncomputable def qf (P : zS) (y : ℝ) : ℝ :=
 open scoped Classical in
 if h:∃ n a:ℕ,a+1<blockLen P n∧y∈qb P n (a+1) then
  let n:=Nat.find h;let a:=Nat.find (YF h)
  y-qv P n (a+1)+qv P n a
 else y
private lemma qcY {P : zS} (Y : zA P)
 {n₁ a₁ n₂ a₂ : ℕ} (eh : a₁ + 1 < blockLen P n₁) (ei : a₂ + 1 < blockLen P n₂)
 {x : ℝ} (ef : x ∈ qb P n₁ a₁) (eg : x ∈ qb P n₂ a₂) :
 qv P n₁ (a₁ + 1) - qv P n₁ a₁ = qv P n₂ (a₂ + 1) - qv P n₂ a₂ := by
 have en: ∀(k m a:ℕ),k≤m → a+1<blockLen P k → x∈qb P k a → ∃ b:ℕ,b+1<blockLen P m∧x∈qb P m b ∧
   qv P m (b+1)-qv P m b=qv P k (a+1)-qv P k a:=by
  intro k m a eo er ej
  induction m with
  | zero=>cases Nat.eq_zero_of_le_zero eo;exact⟨a,er,ej,rfl⟩
  | succ m ih =>
   rcases eq_or_lt_of_le eo with rfl | eD
   · exact⟨a,er,ej,rfl⟩
   · obtain⟨b,hb,ez,eC⟩:=ih (by omega)
     have eb:=ez;rw[qC P Y.m_le (Ya Y) (Yb Y) m (by omega)] at eb
     simp only[ZN,Z8] at eb;obtain⟨j,hj,ey⟩:=eb;have ec:j≤P.r m:=by omega
     have hc:qh P m j+b+1<blockLen P (m+1):=by
      have eB:=qX P Y.m_le (Ya Y) (Yb Y) m;have eE:=(qn P Y.m_le (Ya Y) (Yb Y) m).monotone ec;omega
     refine⟨qh P m j+b,hc,ey,?_⟩
     rw[show qh P m j+b+1=qh P m j+(b+1) from by omega,qal P Y.m_le (Ya Y) (Yb Y) m ec (by omega),
      qal P Y.m_le (Ya Y) (Yb Y) m ec (by omega)]
     linarith
 set M:=max n₁ n₂;obtain⟨el,ew,ee,es⟩:=en n₁ M a₁ (ZS _ _) eh ef
 obtain⟨ek,et,ed,eu⟩:=en n₂ M a₂ (ZT _ _) ei eg;have eA:el=ek:=by
  by_contra ev
  have ex:=(qz P Y.m_le (Ya Y) (Yb Y) M).2
   (ZK.mpr (Z8.mpr (by omega)))
   (ZK.mpr (Z8.mpr (by omega))) ev
  exact X1.mp ex ee ed
 subst eA;linarith
private lemma yb {P : zS} (hP : zA P)
 {n a : ℕ} (ha : a + 1 < blockLen P n) {x : ℝ} (hx : x ∈ qb P n a) :
 qd P x = x - qv P n a + qv P n (a + 1) := by
 classical
 have Y:∃ n' a':ℕ,a'+1<blockLen P n'∧x∈qb P n' a':=⟨n,a,ha,hx⟩;unfold qd;rw[dif_pos Y]
 set n':=Nat.find Y;set a':=Nat.find (YF Y);obtain⟨ec,ed⟩:=YF (YF Y);have eb:=qcY hP ec ha ed hx
 linarith
private lemma qaa {P : zS} (Y : zA P)
 {n a : ℕ} (ha : a + 1 < blockLen P n) {x : ℝ} (hx : x ∈ qb P n a) :
 qd P x ∈ qb P n (a + 1) := by
 rw[yb Y ha hx];unfold qb at hx ⊢;exact⟨by linarith [hx.1],by linarith [hx.2]⟩
private lemma qT {P : zS} (Y : zA P)
 {n a : ℕ} (ha : a + 1 < blockLen P n) {y : ℝ} (hy : y ∈ qb P n (a + 1)) :
 qf P y = y - qv P n (a + 1) + qv P n a := by
 classical
 have ec:∃ n' a':ℕ,a'+1<blockLen P n'∧y∈qb P n' (a'+1):=⟨n,a,ha,hy⟩;unfold qf;rw[dif_pos ec]
 set n':=Nat.find ec;set a':=Nat.find (YF ec);obtain⟨ev,ew⟩:=YF (YF ec)
 have el: ∀(k m b:ℕ),k≤m → b+1<blockLen P k → y∈qb P k (b+1) →
  ∃ c:ℕ,c+1<blockLen P m∧y∈qb P m (c+1)∧qv P m (c+1)-qv P m c=qv P k (b+1)-qv P k b:=by
  intro k m b en hb eo
  induction m with
  | zero=>cases Nat.eq_zero_of_le_zero en;exact⟨b,hb,eo,rfl⟩
  | succ m ih =>
   rcases eq_or_lt_of_le en with rfl | eA
   · exact⟨b,hb,eo,rfl⟩
   · obtain⟨c,hc,eh,ez⟩:=ih (by omega)
     rw[qC P Y.m_le (Ya Y) (Yb Y) m hc] at eh;simp only[ZN,Z8] at eh;obtain⟨j,hj,ey⟩:=eh
     have eb:j≤P.r m:=by omega
     have hd:qh P m j+c+1<blockLen P (m+1):=by
      have ex:=qX P Y.m_le (Ya Y) (Yb Y) m;have eC:=(qn P Y.m_le (Ya Y) (Yb Y) m).monotone eb;omega
     refine⟨qh P m j+c,hd,?_,?_⟩
     · rwa[show qh P m j+c+1=qh P m j+(c+1) from by omega]
     · rw[show qh P m j+c+1=qh P m j+(c+1) from by omega,qal P Y.m_le (Ya Y) (Yb Y) m eb hc,
        qal P Y.m_le (Ya Y) (Yb Y) m eb (by omega)]
       linarith
 set M:=max n' n;obtain⟨ed,ei,ek,er⟩:=el n' M a' (ZS _ _) ev ew
 obtain⟨ee,eg,ej,es⟩:=el n M a (ZT _ _) ha hy;have eB:ed+1=ee+1:=by
  by_contra et
  have eu:=(qz P Y.m_le (Ya Y) (Yb Y) M).2
   (ZK.mpr (Z8.mpr ei))
   (ZK.mpr (Z8.mpr eg)) et
  exact X1.mp eu ek ej
 have ef:ed=ee:=by omega
 subst ef;linarith
private lemma ym {P : zS} (hP : zA P) {x : ℝ} (hx : x ∈ Set.Ico 0 (qq P)) : qf P (qd P x) = x := by
 obtain⟨n,a,ha,Y⟩:=yE hP hx;have eb:=qaa hP ha Y;rw[qT hP ha eb,yb hP ha Y];ring
private lemma qbo {P : zS} (Y : zA P) {y : ℝ} (hy : y ∈ Set.Ico 0 (qq P)) (eb : y ≠ 0) :
 qd P (qf P y) = y := by
 obtain⟨n,a,ha,hya⟩:=qaj Y hy eb;have ec:qf P y∈qb P n a:=by
  rw[qT Y ha hya];unfold qb at hya ⊢;exact⟨by linarith [hya.1],by linarith [hya.2]⟩
 rw[yb Y ha ec,qT Y ha hya];ring
private lemma qas {P : zS} (Y : zA P) {x : ℝ} (hx : x ∈ Set.Ico 0 (qq P)) :
 qd P x ∈ Set.Ico 0 (qq P) ∧ qd P x ≠ 0 := by
 obtain⟨n,a,ha,ed⟩:=yE Y hx;have eb:=qaa Y ha ed;refine⟨qB Y n ha eb,fun h0=>?_⟩
 have ec:(0:ℝ)∈qb P n 0:=by unfold qb;rw[y0 P Y.m_le (Ya Y) (Yb Y) n,zero_add];exact⟨le_rfl,qS P n⟩
 rw[h0] at eb
 have ee:=(qz P Y.m_le (Ya Y) (Yb Y) n).2
  (ZK.mpr (Z8.mpr (by omega:0<blockLen P n)))
  (ZK.mpr (Z8.mpr (by omega:a+1<blockLen P n)))
  (by omega:0≠a+1)
 exact X1.mp ee ec eb
private lemma qds {P : zS} (Y : zA P) {y : ℝ} (hy : y ∈ Set.Ico 0 (qq P)) :
 qf P y ∈ Set.Ico 0 (qq P) := by
 by_cases eb:y=0
 · subst eb;have ee:¬∃ n a:ℕ,a+1<blockLen P n∧(0:ℝ)∈qb P n (a+1):=by
    rintro⟨n,a,ha,h0a⟩;have ef:(0:ℝ)∈qb P n 0:=by
     unfold qb;rw[y0 P Y.m_le (Ya Y) (Yb Y) n,zero_add];exact⟨le_rfl,qS P n⟩
    have ed:0<blockLen P n:=qi P Y.m_le (Ya Y) (Yb Y) n
    exact X1.mp ((qz P Y.m_le (Ya Y) (Yb Y) n).2 (ZK.mpr (Z8.mpr ed))
     (ZK.mpr (Z8.mpr ha)) (by omega)) ef h0a
   unfold qf;rw[dif_neg ee];exact hy
 · obtain⟨n,a,ha,hya⟩:=qaj Y hy eb;have ec:qf P y∈qb P n a:=by
    rw[qT Y ha hya];unfold qb at hya ⊢;exact⟨by linarith [hya.1],by linarith [hya.2]⟩
   exact qB Y n (by omega) ec
private lemma qdt {P : zS} (hP : zA P) {x : ℝ} (hx : x ∉ Set.Ico 0 (qq P)) : qd P x = x := by
 have Y:¬∃ n a:ℕ,a+1<blockLen P n∧x∈qb P n a:=by
  rintro⟨n,a,ha,hxa⟩;exact hx (qB hP n (by omega) hxa)
 unfold qd;rw[dif_neg Y]
private lemma qdu {P : zS} (hP : zA P) {y : ℝ} (hy : y ∉ Set.Ico 0 (qq P)) : qf P y = y := by
 have Y:¬∃ n a:ℕ,a+1<blockLen P n∧y∈qb P n (a+1):=by rintro⟨n,a,ha,hya⟩;exact hy (qB hP n ha hya)
 unfold qf;rw[dif_neg Y]
private lemma qao {P : zS} (hP : zA P) : Measurable (qd P) := by
 intro E hE;let D:ℕ → ℕ → Set ℝ:=fun n a =>if a+1<blockLen P n then qb P n a else ∅
 have Y:qd P ⁻¹' E=((Set.Ico 0 (qq P))ᶜ ∩ E) ∪ ⋃ n:ℕ,⋃ a∈range (blockLen P n),
    D n a∩((fun x=>x-qv P n a+qv P n (a+1)) ⁻¹' E):=by
  ext x;simp only[Set.mem_preimage,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,ZN,Z8]
  by_cases hx:x∈Set.Ico 0 (qq P)
  · simp only[hx,not_true_eq_false,false_and,false_or];constructor
    · intro ed;obtain⟨n,a,ha,eb⟩:=yE hP hx;refine⟨n,a,by omega,by simp[D,ha,eb],?_⟩
      rwa[←yb hP ha eb]
    · rintro⟨n,a,_,hD,hpre⟩;dsimp only[D] at hD;split_ifs at hD with ha
      · rw[yb hP ha hD];exact hpre
      · exact hD.elim
  · simp only[hx,not_false_eq_true,true_and,qdt hP hx];refine⟨Or.inl,fun h=>h.elim id ?_⟩
    rintro⟨n,a,_,hD,_⟩;dsimp only[D] at hD;split_ifs at hD with ha
    · exact absurd (qB hP n (by omega) hD) hx
    · exact hD.elim
 rw[Y]
 refine(Xh.compl.inter hE).union (Xf (fun n =>
  (range (blockLen P n)).measurableSet_biUnion (fun a _=>?_)))
 have ec:zi (D n a):=by dsimp only[D];split_ifs <;> [exact qA P n a;exact MeasurableSet.empty]
 exact ec.inter (((measurable_id.sub measurable_const).add measurable_const) hE)
private lemma q2 {P : zS} (Y : zA P) : Measurable (qf P) := by
 intro E hE;let D:ℕ → ℕ → Set ℝ:=fun n a =>if a+1<blockLen P n then qb P n (a+1) else ∅
 have ed:qf P ⁻¹' E=(((Set.Ico 0 (qq P))ᶜ ∪ {0})∩E) ∪ ⋃ n:ℕ,⋃ a∈range (blockLen P n),
    D n a∩((fun y=>y-qv P n (a+1)+qv P n a) ⁻¹' E):=by
  ext y;simp only[Set.mem_preimage,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,XW,ZN,Z8]
  by_cases hy:y∈Set.Ico 0 (qq P)
  · by_cases eb:y=0
    · subst eb;have eg:qf P 0=0:=by
       have hno:¬∃ n a:ℕ,a+1<blockLen P n∧(0:ℝ)∈qb P n (a+1):=by
        rintro⟨n,a,ha,h0a⟩;have ec:(0:ℝ)∈qb P n 0:=by
         unfold qb;rw[y0 P Y.m_le (Ya Y) (Yb Y) n,zero_add];exact⟨le_rfl,qS P n⟩
        exact X1.mp ((qz P Y.m_le (Ya Y) (Yb Y) n).2 (ZK.mpr (Z8.mpr (by omega)))
         (ZK.mpr (Z8.mpr ha)) (by omega)) ec h0a
       unfold qf;rw[dif_neg hno]
      rw[eg];refine⟨fun h=>Or.inl ⟨Or.inr rfl,h⟩,fun h=>h.elim (fun h1=>h1.2) ?_⟩
      rintro⟨n,a,_,hD,_⟩;dsimp only[D] at hD;split_ifs at hD with ha
      · have ec:(0:ℝ)∈qb P n 0:=by
         unfold qb;rw[y0 P Y.m_le (Ya Y) (Yb Y) n,zero_add];exact⟨le_rfl,qS P n⟩
        exact absurd hD (X1.mp ((qz P Y.m_le (Ya Y) (Yb Y) n).2 (ZK.mpr (Z8.mpr (by omega)))
          (ZK.mpr (Z8.mpr ha)) (by omega)) ec)
      · exact hD.elim
    · simp only[hy,not_true_eq_false,eb,or_self,false_and,false_or];constructor
      · intro eh;obtain⟨n,a,ha,ee⟩:=qaj Y hy eb;refine⟨n,a,by omega,by simp[D,ha,ee],?_⟩
        rwa[←qT Y ha ee]
      · rintro⟨n,a,_,hD,hpre⟩;dsimp only[D] at hD;split_ifs at hD with ha
        · rwa[qT Y ha hD]
        · exact hD.elim
  · rw[qdu Y hy];refine⟨fun h=>Or.inl ⟨Or.inl hy,h⟩,fun h=>h.elim (fun h1=>h1.2) ?_⟩
    rintro⟨n,a,_,hD,_⟩;dsimp only[D] at hD;split_ifs at hD with ha
    · exact absurd (qB Y n ha hD) hy
    · exact hD.elim
 rw[ed]
 refine((Xh.compl.union (Wh 0)).inter hE).union
  (Xf (fun n =>(range (blockLen P n)).measurableSet_biUnion (fun a _=>?_)))
 have ef:zi (D n a):=by dsimp only[D];split_ifs <;> [exact qA P n (a+1);exact MeasurableSet.empty]
 exact ef.inter (((measurable_id.sub measurable_const).add measurable_const) hE)
private lemma qbg {P : zS} (hP : zA P) {n a : ℕ} (ha : a + 1 < blockLen P n) {E : Set ℝ} :
 qa P (qb P n a ∩ qd P ⁻¹' E) = qa P (qb P n (a + 1) ∩ E) := by
 set δ : ℝ:=qv P n (a+1)-qv P n a
 have eb:qb P n a∩qd P ⁻¹' E⊆Set.Ico 0 (qq P) :=z5.trans (qB hP n (by omega))
 have ec:qb P n (a+1)∩E⊆Set.Ico 0 (qq P) :=z5.trans (qB hP n ha);rw[qY eb,qY ec];congr 1
 have Y:(fun x:ℝ=>x + δ) ⁻¹' (qb P n (a+1)∩E)=qb P n a∩qd P ⁻¹' E:=by
  ext x;simp only[z4,XR];constructor
  · rintro⟨hx1,hxE⟩;have hxa:x∈qb P n a:=by
     unfold qb at hx1 ⊢;dsimp only[δ] at hx1;exact⟨by linarith [hx1.1],by linarith [hx1.2]⟩
    refine⟨hxa,?_⟩
    rw[yb hP ha hxa];convert hxE using 1;dsimp only[δ];ring
  · rintro⟨hxa,hxE⟩;refine⟨?_,?_⟩
    · unfold qb at hxa ⊢;dsimp only[δ];exact⟨by linarith [hxa.1],by linarith [hxa.2]⟩
    · change qd P x∈E at hxE;rw[yb hP ha hxa] at hxE;convert hxE using 1;dsimp only[δ];ring
 rw[←Y,measure_preimage_add_right]
private lemma qU {P : zS} (Y : zA P) : zo (qd P) (qa P) (qa P) := by
 refine⟨qao Y,?_⟩
 ext E hE;rw[XB (qao Y) hE];let NR:ℕ → Set ℝ:=fun n=>⋃ a∈range (blockLen P n-1),qb P n a
 let NB:ℕ → Set ℝ:=fun n =>⋃ a∈range (blockLen P n-1),qb P n (a+1)
 have ej:Monotone NR:=by
  refine monotone_nat_of_le_succ (fun n x hx=>?_)
  simp only[NR,ZN,Z8] at hx ⊢;obtain⟨a,ha,eg⟩:=hx;have ev:a+1<blockLen P n:=by omega
  rw[qC P Y.m_le (Ya Y) (Yb Y) n (by omega)] at eg
  simp only[ZN,Z8] at eg;obtain⟨j,hj,eC⟩:=eg;have ew:=qX P Y.m_le (Ya Y) (Yb Y) n
  have eG:=(qn P Y.m_le (Ya Y) (Yb Y) n).monotone (by omega:j≤P.r n)
  exact⟨qh P n j+a,by omega,eC⟩
 have ec:(⋃ n,NR n)=Set.Ico 0 (qq P):=by
  apply Set.Subset.antisymm
  · intro x hx;obtain⟨n,et⟩:=ZN.mp hx;simp only[NR,ZN,Z8] at et;obtain⟨a,ha,eg⟩:=et
    exact qB Y n (by omega) eg
  · intro x hx;obtain⟨n,a,ha,eg⟩:=yE Y hx;exact ZN.mpr ⟨n,mem_biUnion (Z8.mpr (by omega)) eg⟩
 have ei:Monotone NB:=by
  refine monotone_nat_of_le_succ (fun n y hy=>?_)
  simp only[NB,ZN,Z8] at hy ⊢;obtain⟨a,ha,eb⟩:=hy;have ev:a+1<blockLen P n:=by omega
  rw[qC P Y.m_le (Ya Y) (Yb Y) n ev] at eb;simp only[ZN,Z8] at eb;obtain⟨j,hj,eJ⟩:=eb
  have ew:=qX P Y.m_le (Ya Y) (Yb Y) n
  have eG:=(qn P Y.m_le (Ya Y) (Yb Y) n).monotone (by omega:j≤P.r n)
  refine⟨qh P n j+a,by omega,?_⟩
  rwa[show qh P n j+a+1=qh P n j+(a+1) from by omega]
 have ed:(⋃ n,NB n)=Set.Ico 0 (qq P)\{0}:=by
  apply Set.Subset.antisymm
  · intro y hy;obtain⟨n,ey⟩:=ZN.mp hy;simp only[NB,ZN,Z8] at ey;obtain⟨a,ha,eb⟩:=ey
    refine⟨qB Y n (by omega) eb,fun h0=>?_⟩
    rw[XW] at h0;subst h0;have eD:(0:ℝ)∈qb P n 0:=by
     unfold qb;rw[y0 P Y.m_le (Ya Y) (Yb Y) n,zero_add];exact⟨le_rfl,qS P n⟩
    exact X1.mp ((qz P Y.m_le (Ya Y) (Yb Y) n).2 (ZK.mpr (Z8.mpr (by omega)))
     (ZK.mpr (Z8.mpr (by omega))) (by omega)) eD eb
  · rintro y ⟨hy,hy0⟩;obtain⟨n,a,ha,eb⟩:=qaj Y hy hy0
    exact ZN.mpr ⟨n,mem_biUnion (Z8.mpr (by omega)) eb⟩
 have eh: ∀ n,qa P (NR n∩qd P ⁻¹' E)=qa P (NB n∩E):=by
  intro n;have hp:=(qz P Y.m_le (Ya Y) (Yb Y) n).2
  have eF:XX (↑(↑(range (blockLen P n-1))):Set ℕ)
   (fun a=>qb P n a∩qd P ⁻¹' E):=by
   intro en ee ek ef eu;have h1:en<blockLen P n-1:=Z8.mp (ZK.mp ee)
   have h2:ek<blockLen P n-1:=Z8.mp (ZK.mp ef)
   exact(hp (ZK.mpr (Z8.mpr (by omega))) (ZK.mpr (Z8.mpr (by omega))) eu).mono z5 z5
  have ez:XX (↑(↑(range (blockLen P n-1))):Set ℕ)
   (fun a=>qb P n (a+1)∩E):=by
   intro en ee ek ef eu;have h1:en<blockLen P n-1:=Z8.mp (ZK.mp ee)
   have h2:ek<blockLen P n-1:=Z8.mp (ZK.mp ef)
   exact(hp (ZK.mpr (Z8.mpr (by omega))) (ZK.mpr (Z8.mpr (by omega))) (by omega)).mono z5 z5
  have eB:NR n∩qd P ⁻¹' E = ⋃ a∈range (blockLen P n-1),(qb P n a∩qd P ⁻¹' E):=by
   simp only[NR,iUnion_inter]
  have eA:NB n∩E = ⋃ a∈range (blockLen P n-1),(qb P n (a+1)∩E):=by simp only[NB,iUnion_inter]
  rw[eB,eA,measure_biUnion_finset eF (fun a _=>(qA P n a).inter ((qao Y) hE)),
   measure_biUnion_finset ez (fun a _=>(qA P n (a+1)).inter hE)]
  refine Za rfl (fun a ha=>?_)
  have eI:a<blockLen P n-1:=Z8.mp ha;exact qbg Y (by omega)
 have el:Tendsto (fun n=>qa P (NR n∩qd P ⁻¹' E))
  atTop (nhds (qa P (qd P ⁻¹' E))):=by
  have eE:qa P (qd P ⁻¹' E)=qa P (Set.Ico 0 (qq P)∩qd P ⁻¹' E):=by
   unfold qa;rw[MeasureTheory.Measure.smul_apply,MeasureTheory.Measure.smul_apply,ZY Xh,ZY Xh]
   congr 2;ext y;simp only[XR];tauto
  rw[eE,←ec,iUnion_inter]
  simpa[Function.comp_def] using tendsto_measure_iUnion_atTop
   (μ:=qa P) (s:=fun n=>NR n∩qd P ⁻¹' E)
   (fun i j es=>inter_subset_inter_left _ (ej es))
 have er:Tendsto (fun n=>qa P (NB n∩E))
  atTop (nhds (qa P E)):=by
  have eo:qa P ({0}:Set ℝ)=0:=by
   rw[qY (singleton_subset_iff.mpr ⟨le_rfl,yH Y⟩),volume_singleton,mul_zero]
  have eH:qa P E=qa P ((Set.Ico 0 (qq P)\{0})∩E):=by
   have ha:qa P E=qa P (Set.Ico 0 (qq P)∩E):=by
    unfold qa;rw[MeasureTheory.Measure.smul_apply,MeasureTheory.Measure.smul_apply,ZY Xh,ZY Xh]
    congr 2;ext y;simp only[XR];tauto
   rw[ha];have ex:(Set.Ico 0 (qq P)\{0})∩E=(Set.Ico 0 (qq P)∩E)\{0}:=by
    ext y;exact⟨fun ⟨⟨h1,h2⟩,h3⟩=>⟨⟨h1,h3⟩,h2⟩,fun ⟨⟨h1,h3⟩,h2⟩=>⟨⟨h1,h2⟩,h3⟩⟩
   rw[ex,W1 eo]
  rw[eH,←ed,iUnion_inter]
  simpa[Function.comp_def] using tendsto_measure_iUnion_atTop
   (μ:=qa P) (s:=fun n=>NB n∩E)
   (fun i j es=>inter_subset_inter_left _ (ei es))
 simp_rw[eh] at el;exact tendsto_nhds_unique el er
private lemma yM {P : zS} (Y : zA P) : zo (qf P) (qa P) (qa P) := by
 have eb:=qU Y;refine⟨q2 Y,?_⟩
 ext E hE
 rw[MeasureTheory.Measure.map_apply (q2 Y) hE,←eb.measure_preimage ((q2 Y) hE).nullMeasurableSet]
 unfold qa;rw[MeasureTheory.Measure.smul_apply,MeasureTheory.Measure.smul_apply,ZY Xh,ZY Xh];congr 2
 ext x;simp only[XR,z4];constructor
 · rintro⟨hxE,hxI⟩;rw[ym Y hxI] at hxE;exact⟨hxE,hxI⟩
 · rintro⟨hxE,hxI⟩;rw[ym Y hxI];exact⟨hxE,hxI⟩
private lemma qaQ {P : zS} (hP : zA P) {n a t : ℕ} (eb : a + t < blockLen P n) {B : Set ℝ} :
 qa P (qb P n a ∩ (qd P)^[t] ⁻¹' B) = qa P (qb P n (a + t) ∩ B) := by
 induction t generalizing a B with
 | zero=>simp
 | succ t ih =>
  have Y:(qd P)^[t+1] ⁻¹' B=qd P ⁻¹' ((qd P)^[t] ⁻¹' B):=by ext x;simp
  rw[Y,qbg hP (by omega),ih (by omega)]
  rw[Nat.add_assoc,Nat.add_comm 1 t]
private lemma qH {P : zS} (hP : zA P) {n a t : ℕ} (Y : a + t < blockLen P n) {B : Set ℝ} :
 (qa P).real (qb P n a ∩ (qd P)^[t] ⁻¹' B) = (qa P).real (qb P n (a + t) ∩ B) := by
 simp only[Zg,qaQ hP Y]
private lemma qbM {P : zS} (hP : zA P)
 {n a s : ℕ} (hs : s ≤ a) (ha : a < blockLen P n) {y : ℝ} (hy : y ∈ qb P n a) :
 (qf P)^[s] y ∈ qb P n (a - s) := by
 induction s generalizing a y with
 | zero=>simpa using hy
 | succ s ih =>
  obtain⟨a',rfl⟩:=zM (by omega:a≠0)
  have Y:qf P y∈qb P n a':=by
   rw[qT hP ha hy];unfold qb at hy ⊢;exact⟨by linarith [hy.1],by linarith [hy.2]⟩
  rw[iterate_succ_apply,Nat.succ_sub_succ];exact ih (by omega) (by omega) Y
private lemma qaZ {P : zS} (hP : zA P) {n a s : ℕ} (hs : s ≤ a) (ha : a < blockLen P n)
 {B : Set ℝ} (hB : zi B) :
 (qa P).real (qb P n (a - s) ∩ B) = ∫ y in qb P n a,
   ((qf P)^[s] ⁻¹' B).indicator (fun _ => (1 : ℝ)) y ∂(qa P) := by
 have hm:zi ((qf P)^[s] ⁻¹' B):=((q2 hP).iterate s) hB
 rw[setIntegral_indicator hm,MeasureTheory.setIntegral_const,smul_eq_mul,mul_one,Set.inter_comm]
 have h1:qb P n a∩(qf P)^[s] ⁻¹' B=qb P n a∩(qf P)^[s] ⁻¹' (qb P n (a-s)∩B):=by
  ext y;simp only[XR,z4];exact⟨fun ⟨hya,hyB⟩=>⟨hya,qbM hP hs ha hya,hyB⟩,fun ⟨hya,_,hyB⟩=>⟨hya,hyB⟩⟩
 have h2:qa P (qb P n (a-s)∩B)=qa P (qb P n a∩(qf P)^[s] ⁻¹' (qb P n (a-s)∩B)):=by
  have ec:=qaQ hP (n:=n) (a:=a-s) (t:=s)
   (by omega:a-s+s<blockLen P n)
   (B:=(qf P)^[s] ⁻¹' (qb P n (a-s)∩B))
  rw[Z0 hs] at ec;rw[←ec];congr 1;ext x;simp only[XR,z4]
  have Y: ∀(m:ℕ),∀ z∈Set.Ico 0 (qq P),(qf P)^[m] ((qd P)^[m] z)=z:=by
   intro m
   induction m with
   | zero=>intro z _;rfl
   | succ m ihs =>
    intro z hz
    rw[Function.iterate_succ_apply' (qf P),iterate_succ_apply (qd P),
     ihs (qd P z) (qas hP hz).1,ym hP hz]
  constructor
  · rintro⟨hxa,hxB⟩;have eb:=qB hP n (by omega) hxa
    rw[Y s x eb];exact⟨hxa,hxa,hxB⟩
  · rintro⟨hxa,hpre⟩;have eb:=qB hP n (by omega) hxa
    rw[Y s x eb] at hpre;exact hpre
 simp only[Zg,Set.inter_comm B,h2,←h1]
private lemma qa0 {P : zS} (hP : zA P) {n a j k : ℕ} (ha : a < blockLen P n)
 (ed : j + k ≤ P.r n) (Y : k * j + k * (k - 1) / 2 ≤ a) {B : Set ℝ} :
 (qa P).real (ql P n a j ∩ (qd P)^[k * qc P n] ⁻¹' B) = (qa P).real
   (ql P n (a - (k * j + k * (k - 1) / 2)) (j + k) ∩ B) := by
 have eb:=qcy P n j k a Y;have ec:qh P n j+a+k*qc P n<blockLen P (n+1):=by
  rw[eb];have ee:=qX P hP.m_le (Ya hP) (Yb hP) n
  have ef:=(qn P hP.m_le (Ya hP) (Yb hP) n).monotone ed;omega
 unfold ql;rw[qH hP ec,eb]
private lemma qV {α : Type*} [MeasurableSpace α] {ν : ZV α} [XY ν] {E : Set α} : ν.real E ≤ 1 := by
 have h:=Zj (subset_univ E) (ZW ν _);rwa[probReal_univ] at h
private lemma qbp {α β : Type*} {l : Filter β}
 {S : Finset α} {p : α → β → Prop} (h : ∀ a ∈ S, ∀ᶠ b in l, p a b) :
 ∀ᶠ b in l, ∀ a ∈ S, p a b := by
 classical
 induction S using Finset.induction_on with
 | empty=>exact zm (fun _ _ hx=>(notMem_empty _ hx).elim)
 | insert a S _ ih =>
  refine((h a (mem_insert_self a S)).and
   (ih (fun x hx=>h x (mem_insert_of_mem hx)))).mono (fun b ⟨h1,h2⟩ x hx=>?_)
  rcases Finset.mem_insert.mp hx with rfl | Y
  · exact h1
  · exact h2 x Y
private lemma y4 {u : ℕ → ℕ} (Y : Tendsto u atTop atTop) : Tendsto (fun n => u n + 1) atTop atTop :=
 tendsto_atTop.mpr (fun M =>(Y.eventually (ZU M)).mono (fun _ h=>Nat.le_succ_of_le h))
private lemma qcb {α : Type*} [MeasurableSpace α] {ν : ZV α} [XY ν]
 {S : α → α} (hS : IsErgodicFor S ν) {f : α → ℝ} (hf : AEMeasurable f ν)
 (ew : (fun x => f (S x)) =ᵐ[ν] f) :
 ∃ c : ℝ, f =ᵐ[ν] fun _ => c := by
 refine let g:=hf.mk f;?_
 have Y:Measurable g:=hf.measurable_mk;have eo:f =ᵐ[ν] g:=hf.ae_eq_mk
 have er:(fun x=>g (S x)) =ᵐ[ν] g:=by
  have h1:(fun x=>f (S x)) =ᵐ[ν] fun x=>g (S x):=hS.1.quasiMeasurePreserving.ae_eq eo
  exact h1.symm.trans (ew.trans eo)
 have eb: ∀ c:ℝ,ν {x | g x≤c}=0 ∨ ν {x | g x≤c}=1:=by
  intro c;let A:Set α:={x | g x≤c};have eC:zi A:=measurableSet_le Y measurable_const
  have ei:(S ⁻¹' A:Set α) =ᵐ[ν] A:=by
   filter_upwards [er] with x hx
   exact propext (by change g (S x)≤c↔g x≤c;rw[hx])
  have eh: ∀ m:ℕ,(S^[m] ⁻¹' A:Set α) =ᵐ[ν] A:=by
   intro m
   induction m with
   | zero=>exact EventuallyEq.rfl
   | succ m ih =>
    have ex:S^[m+1] ⁻¹' A=S ⁻¹' (S^[m] ⁻¹' A):=rfl;rw[ex]
    exact(hS.1.quasiMeasurePreserving.preimage_ae_eq ih).trans ei
  let E:Set α:=⋂ k:ℕ,⋃ m≥k,S^[m] ⁻¹' A
  have ev:zi E :=Xg (fun k =>Xf (fun m =>Xf (fun _=>(hS.1.measurable.iterate m) eC)))
  have en:S ⁻¹' E=E:=by
   ext x;simp only[E,z4,XV,ZN];constructor
   · intro h k;obtain⟨m,hm,hx⟩:=h k;refine⟨m+1,by omega,?_⟩
     simpa[iterate_succ_apply] using hx
   · intro h k;obtain⟨m,hm,hx⟩:=h (k+1);obtain⟨m',rfl⟩:=zM (by omega:m≠0)
     refine⟨m',by omega,?_⟩
     simpa[iterate_succ_apply] using hx
  have ez:E =ᵐ[ν] A:=by
   filter_upwards [ae_all_iff.mpr eh] with x hx
   exact propext ⟨fun h =>
    let ⟨m,_,hm⟩:=Set.mem_iUnion₂.mp (XV.mp h 0);(eq_iff_iff.mp (hx m)).mp hm,
    fun eB=>XV.mpr (fun k =>Set.mem_iUnion₂.mpr ⟨k,le_rfl,(eq_iff_iff.mp (hx k)).mpr eB⟩)⟩
  rw[←measure_congr ez];rcases hS.2 E ev en with h0 | h1
  · exact Or.inl h0
  · exact Or.inr ((prob_compl_eq_zero_iff ev).mp h1)
 let ee:Set ℝ:={c:ℝ | ν {x | g x≤c}=1};have es:ee.Nonempty:=by
  have ef:(⋃ n:ℕ,{x : α | g x≤(n:ℝ)})=Set.univ:=by
   ext x;simp only[ZN,Set.mem_univ,iff_true];exact exists_nat_ge (g x)
  have ed:Tendsto (fun n:ℕ=>ν {x | g x≤(n:ℝ)})
   atTop (nhds (ν Set.univ)):=by
   rw[←ef]
   exact tendsto_measure_iUnion_atTop
    (μ:=ν) (s:=fun n:ℕ=>{x | g x≤(n:ℝ)})
    (fun i j hij x (hx:g x≤(i:ℝ))=>ZP hx (Zs.mpr hij))
  rw[measure_univ] at ed
  obtain⟨n,hn⟩:=(ed.eventually (Ioi_mem_nhds (by norm_num:(0:ENNReal)<1))).exists
  rcases eb (n:ℝ) with h0 | h1
  · rw[h0] at hn;exact(lt_irrefl 0 hn).elim
  · exact⟨(n:ℝ),h1⟩
 have ej:BddBelow ee:=by
  have ef:(⋃ n:ℕ,{x : α | (-(n:ℝ))<g x})=Set.univ:=by
   ext x;simp only[ZN,Set.mem_univ,iff_true];obtain⟨n,hn⟩:=exists_nat_gt (-g x)
   exact⟨n,neg_lt.mp hn⟩
  have ed:Tendsto (fun n:ℕ=>ν {x | (-(n:ℝ))<g x})
   atTop (nhds (ν Set.univ)):=by
   rw[←ef]
   exact tendsto_measure_iUnion_atTop
    (μ:=ν) (s:=fun n:ℕ=>{x | (-(n:ℝ))<g x})
    (fun i j hij x (hx : -(i:ℝ)<g x) =>ZR (neg_le_neg (Zs.mpr hij)) hx)
  rw[measure_univ] at ed
  obtain⟨n,hn⟩:=(ed.eventually (Ioi_mem_nhds (by norm_num:(0:ENNReal)<1))).exists
  refine⟨-(n:ℝ),fun c hc=>?_⟩
  by_contra eg;push Not at eg
  have ey:{x : α | (-(n:ℝ))<g x}⊆{x | g x≤c}ᶜ :=fun x hx eF=>not_lt.mpr (ZP eF eg.le) hx
  have h0 : ν {x | g x≤c}ᶜ = 0 :=
   (prob_compl_eq_zero_iff (measurableSet_le Y measurable_const)).mpr hc
  have eD:=(Zi ey).trans (le_of_eq h0);exact not_lt.mpr eD hn
 set ec:ℝ:=sInf ee;have ek: ∀ k:ℕ,∀ᵐ x ∂ν,g x≤ec+1/((k+1:ℕ):ℝ):=by
  intro k;obtain⟨c,eA,eu⟩:=lt_sInf_add_pos es (by positivity:(0:ℝ)<1/((k+1:ℕ):ℝ))
  have h1 : ν {x | g x≤c}ᶜ = 0 :=
   (prob_compl_eq_zero_iff (measurableSet_le Y measurable_const)).mpr eA
  have eE: ∀ᵐ x ∂ν,g x≤c:=XC.mpr h1
  filter_upwards [eE] with x hx using ZP hx eu.le
 have el: ∀ k:ℕ,∀ᵐ x ∂ν,ec-1/((k+1:ℕ):ℝ)<g x:=by
  intro k;set d:=ec-1/((k+1:ℕ):ℝ)
  have et:d∉ee:=fun hd =>not_lt.mpr (csInf_le ej hd) (by
    have hp:(0:ℝ)<1/((k+1:ℕ):ℝ):=by positivity
    dsimp only[d];linarith)
  have h0 : ν {x | g x≤d}=0:=(eb d).resolve_right et;refine XC.mpr ?_
  have hs:{x : α | ¬d<g x}={x : α | g x≤d}:=by ext x;exact not_lt
  rw[hs,h0]
 refine⟨ec,eo.trans ?_⟩
 filter_upwards [ae_all_iff.mpr ek,ae_all_iff.mpr el] with x hxu hxl
 apply WB
 · refine le_of_forall_pos_le_add (fun ε hε=>?_)
   obtain⟨k,hk⟩:=exists_nat_one_div_lt hε
   have eH:g x≤ec+1/((k:ℝ)+1):=by simpa[Nat.cast_add] using hxu k
   linarith
 · by_contra eg;push Not at eg;obtain⟨k,hk⟩:=exists_nat_one_div_lt (sub_pos.mpr eg)
   have eG:ec-1/((k:ℝ)+1)<g x:=by simpa[Nat.cast_add] using hxl k
   linarith
private lemma qbq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
 (U : H →ₗᵢ[ℝ] H) (f : H) (eh : ∀ h : H, U h = h → inner ℝ f h = 0) :
 Tendsto
  (fun R : ℕ => ‖((R : ℝ)⁻¹) • ∑ i ∈ range R, U^[i] f‖)
  atTop (nhds 0) := by
 let L:H →ₗ[ℝ] H:=LinearMap.id-U.toLinearMap
 let K:Submodule ℝ H:=(LinearMap.range L).topologicalClosure;have ee: ∀ h∈Kᗮ,U h=h:=by
  intro h hh
  have h0:inner ℝ (L h) h=0 :=
   (Submodule.mem_orthogonal K h).mp hh (L h) (Submodule.le_topologicalClosure _ ⟨h,rfl⟩)
  have eg : ‖h-U h‖^2=0:=by
   have eo : ‖h-U h‖^2 = ‖h‖^2-2*inner ℝ h (U h) + ‖U h‖^2:=norm_sub_sq_real h (U h)
   rw[U.norm_map] at eo;have ew:inner ℝ (h-U h) h = ‖h‖^2-inner ℝ h (U h):=by
    rw[inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm]
   have ev:inner ℝ (h-U h) h=0:=h0;linarith
  exact(sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp eg))).symm
 have er:f∈K:=by
  have ex:IsClosed (K:Set H):=Submodule.isClosed_topologicalClosure _
  have :f∈Kᗮᗮ:=(Submodule.mem_orthogonal Kᗮ f).mpr
   (fun h hh=>by rw[real_inner_comm];exact eh h (ee h hh))
  rwa[K.orthogonal_orthogonal] at this
 let A:ℕ → H → H:=fun R v=>((R:ℝ)⁻¹) • ∑ i∈range R,U^[i] v
 have Y: ∀(i:ℕ) (v:H),‖U^[i] v‖ = ‖v‖:=by
  intro i v
  induction i generalizing v with
  | zero=>rfl
  | succ i ih=>rw[Zm,U.norm_map,ih]
 have ef: ∀(R:ℕ) (v w:H),‖A R v-A R w‖ ≤ ‖v-w‖:=by
  intro R v w;rcases eq_or_ne R 0 with rfl | hR
  · simp[A]
  have ec: ∀ i:ℕ,U^[i] v-U^[i] w=U^[i] (v-w):=by
   intro i
   induction i with
   | zero=>rfl
   | succ i ih =>
    simp only[Zm,←ih,map_sub]
  have en:A R v-A R w=((R:ℝ)⁻¹) • ∑ i∈range R,U^[i] (v-w):=by simp only[A,←smul_sub,←zH,ec]
  rw[en,norm_smul,norm_eq_abs,zE (by positivity)]
  calc
   ((R:ℝ)⁻¹) * ‖∑ i∈range R,U^[i] (v-w)‖
     ≤ ((R:ℝ)⁻¹) * ∑ i∈range R,‖U^[i] (v-w)‖ :=Zo (norm_sum_le _ _) (by positivity)
   _ = ‖v-w‖:=by
    simp only[Y,sum_const,ZM,nsmul_eq_mul];have el:(R:ℝ)≠0:=Nat.cast_ne_zero.mpr hR;field_simp
 have eb: ∀(g:H) (R:ℕ),1≤R → ‖A R (L g)‖ ≤ 2 * ‖g‖ / (R:ℝ):=by
  intro g R hR;have ek:(∑ i∈range R,U^[i] (g-U g))=g-U^[R] g:=by
   induction R with
   | zero=>simp
   | succ m ih =>
    rw[ZL];have ei:U^[m] (g-U g)=U^[m] g-U^[m+1] g:=by
     have : ∀ k,U^[k] (g-U g)=U^[k] g-U^[k] (U g):=by
      intro k;induction k with
      | zero=>rfl
      | succ k ihk =>
       rw[Function.iterate_succ_apply',ihk,map_sub,Function.iterate_succ_apply',Zm]
     rw[this m,iterate_succ_apply]
    rw[ei];rcases eq_or_ne m 0 with rfl | hm
    · simp
    · rw[ih (by omega)];abel
  change ‖((R:ℝ)⁻¹) • ∑ i∈range R,U^[i] (g-U g)‖ ≤ _
  rw[ek,norm_smul,norm_eq_abs,zE (by positivity),inv_mul_eq_div]
  refine Zn ?_ (by positivity)
  calc
   ‖g-U^[R] g‖ ≤ ‖g‖ + ‖U^[R] g‖:=norm_sub_le _ _
   _ = 2 * ‖g‖:=by rw[Y];ring
 rw[zD];intro ε hε;obtain⟨y,ed,eu⟩:=Metric.mem_closure_iff.mp er (ε / 2) (YV hε);obtain⟨g,rfl⟩:=ed
 set ej:ℕ:=max 1 (Nat.ceil (4 * ‖g‖ / ε)+1);refine⟨ej,fun R hR=>?_⟩
 rw[Z5,sub_zero,zE (norm_nonneg _)];have et:1≤R:=ZP (ZS _ _) hR
 have el:(0:ℝ)<(R:ℝ):=Nat.cast_pos.mpr (by omega)
 have es:2 * ‖g‖ / (R:ℝ) < ε / 2:=by
  rw[Wo el];have h1:4 * ‖g‖ / ε < (R:ℝ):=by
   have ha:Nat.ceil (4 * ‖g‖ / ε)+1≤R:=ZP (ZT _ _) hR
   have hb:4 * ‖g‖ / ε ≤ (Nat.ceil (4 * ‖g‖ / ε):ℝ):=YD _
   have hc:(Nat.ceil (4 * ‖g‖ / ε):ℝ)+1≤(R:ℝ):=by exact_mod_cast ha
   linarith
  have :=(Wo hε).mp h1;linarith
 calc
  ‖A R f‖ ≤ ‖A R f-A R (L g)‖ + ‖A R (L g)‖:=by
   simpa using norm_add_le (A R f-A R (L g)) (A R (L g))
  _ ≤ ‖f-L g‖ + 2 * ‖g‖ / (R:ℝ):=zv (ef R f (L g)) (eb g R et)
  _ < ε / 2 + ε / 2:=add_lt_add (by rwa[dist_eq_norm] at eu) es
  _ = ε:=add_halves ε
private lemma qch {α : Type*} [MeasurableSpace α] {ν : ZV α} [XY ν]
 {S : α → α} (hS : IsErgodicFor S ν) {B : Set α} (hB : zi B) :
 Tendsto
  (fun R : ℕ =>∫ x, |((R : ℝ)⁻¹) * (∑ i ∈ range R, (S^[i] ⁻¹' B).indicator (fun _ => (1 : ℝ)) x) -
    ν.real B| ∂ν)
  atTop (nhds 0) := by
 let U:Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ν :=Lp.compMeasurePreservingₗᵢ ℝ S hS.1
 let φ : α → ℝ:=fun x=>B.indicator (fun _=>(1:ℝ)) x - ν.real B
 have hφ_mem:MemLp φ 2 ν :=((memLp_const (1:ℝ)).indicator hB).sub (memLp_const _)
 let f:Lp ℝ 2 ν:=hφ_mem.toLp φ;have ef: ∀ h:Lp ℝ 2 ν,U h=h → inner ℝ f h=0:=by
  intro h hh
  have ei:(fun x=>(h : α → ℝ) (S x)) =ᵐ[ν] (h : α → ℝ) :=
   (Lp.coeFn_compMeasurePreserving h hS.1).symm.trans
    (EventuallyEq.of_eq (congrArg (fun v:Lp ℝ 2 ν=>(v : α → ℝ)) hh))
  obtain⟨c,hc⟩:=qcb hS (Lp.aestronglyMeasurable h).aemeasurable ei;rw[L2.inner_def]
  have es:(fun x=>inner ℝ (f x) (h x)) =ᵐ[ν] fun x=>c * φ x:=by
   filter_upwards [hφ_mem.coeFn_toLp,hc] with x hfx hhx
   rw[hfx,hhx];exact rfl
  rw[z1 es,Y2];have ee:(∫ x,φ x ∂ν)=0:=by
   dsimp only[φ]
   rw[MeasureTheory.integral_sub ((MeasureTheory.integrable_const (1:ℝ)).indicator hB) (Zl _),
    MeasureTheory.integral_indicator hB,Xu,
    integral_const,probReal_univ,smul_eq_mul,one_smul,
    mul_one,sub_self]
  rw[ee,mul_zero]
 have en:=qbq U f ef
 have eb: ∀ i:ℕ,((U^[i] f:Lp ℝ 2 ν) : α → ℝ) =ᵐ[ν]
  fun x=>(S^[i] ⁻¹' B).indicator (fun _=>(1:ℝ)) x - ν.real B:=by
  intro i
  induction i with
  | zero=>simpa[φ] using hφ_mem.coeFn_toLp
  | succ i ih =>
   have h1:((U (U^[i] f):Lp ℝ 2 ν) : α → ℝ) =ᵐ[ν]
    fun x=>(U^[i] f : α → ℝ) (S x) :=
    Lp.coeFn_compMeasurePreserving (U^[i] f) hS.1
   have h2:(fun x=>(U^[i] f : α → ℝ) (S x)) =ᵐ[ν]
    fun x=>(S^[i] ⁻¹' B).indicator (fun _=>(1:ℝ)) (S x) - ν.real B :=
    hS.1.quasiMeasurePreserving.ae_eq ih
   rw[Zm]
   filter_upwards [h1,h2] with x hx1 hx2
   rw[hx1,hx2];congr 1
 refine WS (zm (fun R =>Ze (fun _=>WG _))) ((ZU 1).mono (fun R hR=>?_)) en
 let Y:Lp ℝ 2 ν:=((R:ℝ)⁻¹) • ∑ i∈range R,U^[i] f
 have ec:(Y : α → ℝ) =ᵐ[ν] fun x =>
  ((R:ℝ)⁻¹)*(∑ i∈range R,(S^[i] ⁻¹' B).indicator (fun _=>(1:ℝ)) x) - ν.real B:=by
  have el:((∑ i∈range R,U^[i] f:Lp ℝ 2 ν) : α → ℝ) =ᵐ[ν]
   fun x=>∑ i∈range R,((S^[i] ⁻¹' B).indicator (fun _=>(1:ℝ)) x - ν.real B):=by
   have eg: ∀ M:ℕ,((∑ i∈range M,U^[i] f:Lp ℝ 2 ν) : α → ℝ) =ᵐ[ν]
     ∑ i∈range M,((U^[i] f:Lp ℝ 2 ν) : α → ℝ):=fun M=>by
    induction M with
    | zero=>simpa using (Lp.coeFn_zero ℝ 2 ν)
    | succ m ihm =>
     rw[ZL,ZL];refine(Lp.coeFn_add _ _).trans ?_
     filter_upwards [ihm] with x hx
     simp only[Pi.add_apply,Finset.sum_apply] at hx ⊢;rw[hx]
   refine(eg R).trans ?_
   have ej:=(ae_ball_iff (range R).countable_toSet).mpr (fun i _=>eb i)
   filter_upwards [ej] with x hx
   simp only[Finset.sum_apply];exact Za rfl (fun i hi=>hx i hi)
  filter_upwards [Lp.coeFn_smul ((R:ℝ)⁻¹) (∑ i∈range R,U^[i] f),el] with x hx1 hx2
  simp only[Pi.smul_apply,smul_eq_mul] at hx1
  rw[hx1,hx2,Finset.sum_sub_distrib,sum_const,Finset.card_range,nsmul_eq_mul,mul_sub]
  have eu:(R:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
  congr 1;field_simp
 have ed:(∫ x,|((R:ℝ)⁻¹)*(∑ i∈range R,(S^[i] ⁻¹' B).indicator (fun _=>(1:ℝ)) x) -
  ν.real B| ∂ν) = ∫ x,‖(Y : α → ℝ) x‖ ∂ν :=
  z1 (ec.mono (fun x hx=>by dsimp only;rw[norm_eq_abs,hx]))
 rw[ed];have eg:(∫ x,‖(Y : α → ℝ) x‖ ∂ν) ≤ ‖Y‖:=by
  have et:MemLp (Y : α → ℝ) 2 ν:=Lp.memLp Y
  have er:=eLpNorm_le_eLpNorm_of_exponent_le (μ:=ν) (f:=(Y : α → ℝ))
   (p:=1) (q:=2) (by norm_num)
  have eh:eLpNorm (Y : α → ℝ) 2 ν ≠ ⊤:=et.ne;have ek:=toReal_mono eh er;rw[←Lp.norm_def Y] at ek
  have eo:(eLpNorm (Y : α → ℝ) 1 ν).toReal = ∫ x,‖(Y : α → ℝ) x‖ ∂ν:=by
   rw[integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable Y),
    eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable Y)]
  rwa[eo] at ek
 exact eg
private lemma qcB {P : zS} (hP : zA P) : IsErgodicFor (qd P) (qa P) := by
 have :=qo hP;have eN:=qU hP;refine⟨eN,fun E hE eo=>?_⟩
 have eb: ∀ n a,a<blockLen P n → (qa P).real (qb P n a∩E)=(qa P).real (qb P n 0∩E):=by
  intro n a ha;have er:(qd P)^[a] ⁻¹' E=E:=by
   induction a with
   | zero=>rfl
   | succ k ih =>
    have h1:(qd P)^[k+1] ⁻¹' E=qd P ⁻¹' ((qd P)^[k] ⁻¹' E):=rfl;rw[h1,ih (Nat.lt_of_succ_lt ha),eo]
  have h:=qH hP (n:=n) (a:=0) (t:=a) (by simpa using ha) (B:=E)
  rw[zero_add,er] at h;exact h.symm
 have Y: ∀ n (B:Set ℝ),yK P n B → (qa P).real (B∩E)=((qa P).real (qb P n 0∩E) /
    (qa P).real (qb P n 0))*(qa P).real B:=by
  rintro n _ ⟨S,hS,rfl⟩;have eh:0<blockLen P n:=qi P hP.m_le (Ya hP) (Yb hP) n
  have eL:=(qz P hP.m_le (Ya hP) (Yb hP) n).2
  have el:(S:Set ℕ)⊆↑(range (blockLen P n)) :=fun a ha=>ZK.mpr (Z8.mpr (hS a ha))
  have eA:XX (S:Set ℕ) (qb P n):=eL.subset el
  have ez:XX (S:Set ℕ) (fun a=>qb P n a∩E) :=fun eU es eS et eI =>(eA es et eI).mono z5 z5
  have eJ:(⋃ a∈S,qb P n a)∩E = ⋃ a∈S,(qb P n a∩E) :=Set.iUnion₂_inter _ _
  rw[eJ,measureReal_biUnion_finset ez (fun a _=>(qA P n a).inter hE),measureReal_biUnion_finset eA
    (fun a _=>qA P n a)]
  have ex:∑ a∈S,(qa P).real (qb P n a∩E)=(S.card:ℝ)*(qa P).real (qb P n 0∩E):=by
   rw[Finset.sum_congr rfl (fun a ha=>eb n a (hS a ha)),sum_const,nsmul_eq_mul]
  have ey:∑ a∈S,(qa P).real (qb P n a)=(S.card:ℝ)*(qa P).real (qb P n 0):=by
   have eB: ∀ a∈S,(qa P).real (qb P n a)=(qa P).real (qb P n 0) :=fun a ha=>by
     rw[qm hP n (hS a ha),qm hP n eh]
   rw[Za rfl eB,sum_const,nsmul_eq_mul]
  have e3:0<(qa P).real (qb P n 0):=by rw[qm hP n eh];exact div_pos (qS P n) (yH hP)
  rw[ex,ey];field_simp
 have eZ:(qa P).real E=(qa P).real E*(qa P).real E:=by
  refine eq_of_forall_dist_le (fun ε hε=>?_)
  set δ : ℝ:=min (1/4) (ε / 8);have hδ : 0 < δ:=by positivity
  obtain⟨ev,B,hB,e4⟩:=yP hP hE hδ
  have ee:Tendsto
   (fun n=>(qa P).real (Set.Ico 0 (qF P n))) atTop (nhds 1):=by
   have h1: ∀ n,(qa P).real (Set.Ico 0 (qF P n))=qF P n/qq P:=by
    intro n;have hL:=yH hP;have eY:0≤qF P n :=ZP zero_le_one (qbl P hP.m_le (Ya hP) (Yb hP) n)
    rw[MeasureTheory.measureReal_def,qY (Ico_subset_Ico_right (yW hP n)),
     volume_Ico,sub_zero,←ofReal_inv_of_pos hL,
     ← WY (YS.mpr hL.le),
     zh (by positivity),inv_mul_eq_div]
   simp_rw[h1];have hL:=(yH hP).ne';simpa[div_self hL] using (qaV hP).div_const (qq P)
  obtain⟨ek,eD⟩:=(ee.eventually (Ioi_mem_nhds (by linarith:1 - δ < 1))).exists
  set n:=max ev ek;have eC:yK P n B:=qbn hP (ZS _ _) hB;set C:=Set.Ico (0:ℝ) (qF P n)
  have eQ:yK P n C :=⟨range (blockLen P n),fun _ ha=>Z8.mp ha,
    ((qz P hP.m_le (Ya hP) (Yb hP) n).1).symm⟩
  have eT:1 - δ < (qa P).real C:=by
   have eG:(qa P).real (Set.Ico 0 (qF P ek))≤(qa P).real C :=Zj (Ico_subset_Ico_right
     (qay P hP.m_le (Ya hP) (Yb hP) (ZT _ _)))
   linarith
  set β : ℝ:=(qa P).real (qb P n 0∩E)/(qa P).real (qb P n 0);have hβ0:0 ≤ β:=by positivity
  have hβ1 : β ≤ 1:=div_le_one_of_le₀ (Zj z5) Zh;have eX:=Y n B eC;have e0:=Y n C eQ
  have eV:(qa P).real C≤1:=qV;have eW:(qa P).real Cᶜ < δ:=by
   rw[probReal_compl_eq_one_sub Xh];linarith
  have ec : |(qa P).real (C∩E)-(qa P).real E| ≤ δ:=by
   rw[abs_le];have ej:(qa P).real (C∩E)≤(qa P).real E :=Zj Z9;refine⟨?_,by linarith⟩
   have eg:E⊆(C∩E)∪Cᶜ:=fun x hx=>by
    by_cases eu:x∈C
    · exact Or.inl ⟨eu,hx⟩
    · exact Or.inr eu
   have :=(Zj (μ:=qa P) eg).trans (Y7 (C∩E) Cᶜ);linarith
  have hβE : |β - (qa P).real E| ≤ 2 * δ:=by
   have : |β * (qa P).real C - β| ≤ δ:=by rw[abs_le];constructor <;> nlinarith
   rw[abs_le] at this ec ⊢;constructor <;> linarith
  have ed : |(qa P).real (B∩E)-(qa P).real E| ≤ δ:=by
   have eP:E\(B∩E)⊆symmDiff E B:=fun x hx=>Or.inl ⟨hx.1,fun h=>hx.2 ⟨h,hx.1⟩⟩
   rw[abs_le];have ej:(qa P).real (B∩E)≤(qa P).real E :=Zj Z9;refine⟨?_,by linarith⟩
   have eg:E⊆(B∩E)∪symmDiff E B:=fun x hx=>by
    by_cases ei:x∈B
    · exact Or.inl ⟨ei,hx⟩
    · exact Or.inr (Or.inl ⟨hx,ei⟩)
   have :=(Zj (μ:=qa P) eg).trans (Y7 (B∩E) (symmDiff E B));linarith
  have ef : |(qa P).real B-(qa P).real E| ≤ δ:=by
   classical
   have eR:E⊆B∪symmDiff E B:=fun x hx =>if ei:x∈B then Or.inl ei else Or.inr (Or.inl ⟨hx,ei⟩)
   have eO:B⊆E∪symmDiff E B:=fun x hx =>if hxE:x∈E then Or.inl hxE else Or.inr (Or.inr ⟨hx,hxE⟩)
   have h1:=(Zj (μ:=qa P) eR).trans (Y7 B (symmDiff E B))
   have h2:=(Zj (μ:=qa P) eO).trans (Y7 E (symmDiff E B));rw[abs_le];constructor <;> linarith
  have eF:0≤(qa P).real E:=Zh;have eH:(qa P).real E≤1:=qV;have eK:(qa P).real B≤1:=qV
  have ew:0≤(qa P).real B:=Zh;have en : |β * (qa P).real B-(qa P).real E*(qa P).real E| ≤ 3 * δ:=by
   calc
    |β * (qa P).real B-(qa P).real E*(qa P).real E|
      ≤ |β - (qa P).real E| * (qa P).real B+(qa P).real E * |(qa P).real B-(qa P).real E|:=by
       have eE : β * (qa P).real B-(qa P).real E*(qa P).real E =
        (β - (qa P).real E)*(qa P).real B+(qa P).real E*((qa P).real B-(qa P).real E) :=by
        ring
       rw[eE]
       exact(abs_add_le _ _).trans (by
        rw[WH,WH,zE ew,zE eF])
    _ ≤ 2 * δ * 1+1 * δ:=zv (mul_le_mul hβE eK ew (by positivity))
     (mul_le_mul eH ef (WG _) zero_le_one)
    _ = 3 * δ:=by ring
  have hδle : δ ≤ ε / 8:=min_le_right _ _;rw[Z5,abs_le];rw[abs_le] at ed en;constructor <;> linarith
 have eM:(qa P).real E=0∨(qa P).real E=1:=by
  have :(qa P).real E*((qa P).real E-1)=0:=by linarith
  rcases mul_eq_zero.mp this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)
 rcases eM with h0 | h1
 · left
   exact(measureReal_eq_zero_iff (h:=ZW _ _)).mp h0
 · right
   rw[prob_compl_eq_zero_iff hE];have :(qa P E).toReal=(1:ENNReal).toReal :=by simpa[Zg] using h1
   exact(toReal_eq_toReal_iff' (ZW _ _) one_ne_top).mp this
private lemma qbV {P : zS} (hP : zA P) {k : ℕ} (hk : IsErgodicFor ((qd P)^[k]) (qa P)) :
 IsErgodicFor ((qf P)^[k]) (qa P) := by
 have eh:=(yM hP).iterate k;refine⟨eh,fun E hE ed=>?_⟩
 have eb: ∀ x∈Set.Ico 0 (qq P),(qf P)^[k] ((qd P)^[k] x)=x:=by
  intro x Y;have eg: ∀(m:ℕ) (y:ℝ),y∈Set.Ico 0 (qq P) → (qf P)^[m] ((qd P)^[m] y)=y:=fun m=>by
   induction m with
   | zero=>intro _ _;rfl
   | succ m ih =>
    intro y hy
    rw[Function.iterate_succ_apply' (qf P),iterate_succ_apply (qd P),
     ih (qd P y) (qas hP hy).1,ym hP hy]
  exact eg k x Y
 have ee:((qd P)^[k] ⁻¹' E:Set ℝ) =ᵐ[qa P] E:=by
  have ei: ∀ᵐ x ∂(qa P),x∈Set.Ico 0 (qq P):=by
   rw[XC];unfold qa;rw[MeasureTheory.Measure.smul_apply,ZY Xh]
   have h0:{x:ℝ | x∉Set.Ico 0 (qq P)}∩Set.Ico 0 (qq P) = ∅:=by
    ext x;exact⟨fun ⟨h1,h2⟩=>h1 h2,False.elim⟩
   rw[h0,MeasureTheory.measure_empty,smul_zero]
  filter_upwards [ei] with x Y
  apply propext
  have h2:(qd P)^[k] x∈(qf P)^[k] ⁻¹' E↔x∈E:=by change (qf P)^[k] ((qd P)^[k] x)∈E↔x∈E;rw[eb x Y]
  rwa[ed] at h2
 have ef: ∀ m:ℕ,(((qd P)^[k])^[m] ⁻¹' E:Set ℝ) =ᵐ[qa P] E:=by
  intro m
  induction m with
  | zero=>exact EventuallyEq.rfl
  | succ m ih =>
   have ek:((qd P)^[k])^[m+1] ⁻¹' E=(qd P)^[k] ⁻¹' (((qd P)^[k])^[m] ⁻¹' E):=by ext x;simp
   rw[ek];exact(hk.1.quasiMeasurePreserving.preimage_ae_eq ih).trans ee
 let F:Set ℝ:=⋂ n:ℕ,⋃ m≥n,((qd P)^[k])^[m] ⁻¹' E
 have en:zi F :=Xg (fun n=>Xf (fun m =>Xf (fun _=>(hk.1.measurable.iterate m) hE)))
 have ec:(qd P)^[k] ⁻¹' F=F:=by
  ext x;simp only[F,z4,XV,ZN];constructor
  · intro h n;obtain⟨m,hm,Y⟩:=h n;exact⟨m+1,by omega,by simpa[iterate_succ_apply] using Y⟩
  · intro h n;obtain⟨m,hm,Y⟩:=h (n+1);obtain⟨m',rfl⟩:=zM (by omega:m≠0)
    exact⟨m',by omega,by simpa[iterate_succ_apply] using Y⟩
 have ej:F =ᵐ[qa P] E:=by
  filter_upwards [ae_all_iff.mpr ef] with x Y
  exact propext ⟨fun h =>
   let ⟨m,_,hm⟩:=Set.mem_iUnion₂.mp (XV.mp h 0)
   (eq_iff_iff.mp (Y m)).mp hm,
   fun el=>XV.mpr (fun n =>Set.mem_iUnion₂.mpr ⟨n,le_rfl,(eq_iff_iff.mp (Y n)).mpr el⟩)⟩
 rw[←measure_congr ej,←measure_congr ej.compl];exact hk.2 F en ec
private def y5 (P : zS) (t : ℕ → ℕ) : Prop :=∀ A B:Set ℝ,zi A → zi B → Tendsto (fun n:ℕ =>
    (qa P).real (A∩(qd P)^[t n] ⁻¹' B))
   atTop (nhds ((qa P).real A*(qa P).real B))
private def q7 (P : zS) (t : ℕ → ℕ) : Prop :=∀(N:ℕ) (B:Set ℝ),yK P N B → Tendsto (fun n:ℕ =>
    ∑ a∈range (blockLen P n),|(qa P).real (qb P n a∩(qd P)^[t n] ⁻¹' B) -
      (qa P).real (qb P n a)*(qa P).real B|)
   atTop (nhds 0)
private lemma yj {α : Type*} [MeasurableSpace α] (ν : ZV α) [IsFiniteMeasure ν] (A B : Set α) :
 |ν.real A - ν.real B| ≤ ν.real (symmDiff A B) := by
 classical
 have h1:A⊆B∪symmDiff A B:=fun x hx =>if h:x∈B then Or.inl h else Or.inr (Or.inl ⟨hx,h⟩)
 have Y:B⊆A∪symmDiff A B:=fun x hx =>if h:x∈A then Or.inl h else Or.inr (Or.inr ⟨hx,h⟩)
 have m1:=(Zj (μ:=ν) h1).trans (Y7 B (symmDiff A B))
 have m2:=(Zj (μ:=ν) Y).trans (Y7 A (symmDiff A B));rw[abs_le];constructor <;> linarith
private lemma yn {P : zS} (hP : zA P) {t : ℕ → ℕ} (ht : q7 P t) : y5 P t := by
 have :=qo hP;have ev:=qU hP;intro A B hA hB;rw[zD];intro ε hε;set δ : ℝ:=ε / 6
 have hδ : 0 < δ:=by positivity
 obtain⟨er,eb,ej,ee⟩:=yP hP hA hδ;obtain⟨es,Y,ei,ef⟩:=yP hP hB hδ;have ed:=yL ei
 obtain⟨eu,ek⟩:=(zD.mp (ht es Y ei)) δ hδ;refine⟨max er eu,fun n hn=>?_⟩
 rw[Z5];obtain⟨S,hS,ec⟩:=qbn hP (ZP (ZS _ _) hn) ej
 have eg:S⊆range (blockLen P n) :=fun a ha=>Z8.mpr (hS a ha)
 have el : |(qa P).real (eb∩(qd P)^[t n] ⁻¹' Y)-(qa P).real eb*(qa P).real Y| < δ:=by
  have eA:=(qz P hP.m_le (Ya hP) (Yb hP) n).2
  have ex:(S:Set ℕ)⊆↑(range (blockLen P n)) :=fun a ha=>ZK.mpr (eg ha)
  have et:XX (S:Set ℕ) (qb P n):=eA.subset ex
  have ew:XX (S:Set ℕ)
   (fun a=>qb P n a∩(qd P)^[t n] ⁻¹' Y) :=
   fun eE en eD eo ez =>(et en eo ez).mono z5 z5
  have h1:(qa P).real (eb∩(qd P)^[t n] ⁻¹' Y) = ∑ a∈S,(qa P).real (qb P n a∩(qd P)^[t n] ⁻¹' Y):=by
   rw[ec,Set.iUnion₂_inter,measureReal_biUnion_finset ew
    (fun a _=>(qA P n a).inter ((ev.iterate (t n)).measurable ed))]
  have h2:(qa P).real eb*(qa P).real Y = ∑ a∈S,(qa P).real (qb P n a)*(qa P).real Y:=by
   rw[ec,measureReal_biUnion_finset et (fun a _=>qA P n a),Finset.sum_mul]
  rw[h1,h2,←zH];have h3:=ek n (ZP (ZT _ _) hn);rw[Z5,sub_zero,zE (Zc (fun _ _=>WG _))] at h3
  calc
   |∑ a∈S,((qa P).real (qb P n a∩(qd P)^[t n] ⁻¹' Y)-(qa P).real (qb P n a)*(qa P).real Y)|
     ≤ ∑ a∈S,|(qa P).real (qb P n a∩(qd P)^[t n] ⁻¹' Y)-(qa P).real (qb P n a)*(qa P).real Y| :=
      abs_sum_le_sum_abs _ _
   _ ≤ ∑ a∈range (blockLen P n),|(qa P).real (qb P n a∩(qd P)^[t n] ⁻¹' Y) -
     (qa P).real (qb P n a)*(qa P).real Y| :=
    sum_le_sum_of_subset_of_nonneg eg (fun _ _ _=>WG _)
   _ < δ:=h3
 have eB : |(qa P).real (A∩(qd P)^[t n] ⁻¹' B)-(qa P).real (eb∩(qd P)^[t n] ⁻¹' B)| < δ:=by
  refine ZR (yj _ _ _) (ZR (Zj ?_) ee)
  intro x hx;simp only[Set.mem_symmDiff,XR] at hx ⊢
  tauto
 have eC : |(qa P).real (eb∩(qd P)^[t n] ⁻¹' B)-(qa P).real (eb∩(qd P)^[t n] ⁻¹' Y)| < δ:=by
  have eh:(qa P).real
   ((qd P)^[t n] ⁻¹' symmDiff B Y)=(qa P).real (symmDiff B Y):=by
   simp only[MeasureTheory.measureReal_def,
    (ev.iterate (t n)).measure_preimage (hB.symmDiff ed).nullMeasurableSet]
  refine ZR (yj _ _ _) (ZR (Zj ?_) (eh.symm▸ef))
  intro x hx;simp only[Set.mem_symmDiff,XR,z4] at hx ⊢
  tauto
 have ey : |(qa P).real eb*(qa P).real Y-(qa P).real A*(qa P).real B| ≤ 2 * δ:=by
  have ha:=(yj (qa P) A eb).trans ee.le;have hb:=(yj (qa P) B Y).trans ef.le
  have h1:(qa P).real Y≤1:=qV;have h2:(qa P).real A≤1:=qV;have h3:0≤(qa P).real Y:=Zh
  have h4:0≤(qa P).real A:=Zh
  calc
   |(qa P).real eb*(qa P).real Y-(qa P).real A*(qa P).real B|
     = |((qa P).real eb-(qa P).real A)*(qa P).real Y +
      (qa P).real A*((qa P).real Y-(qa P).real B)|:=by
      ring_nf
   _ ≤ |(qa P).real eb-(qa P).real A| * (qa P).real Y +
    (qa P).real A * |(qa P).real Y-(qa P).real B| :=
    (abs_add_le _ _).trans (by rw[WH,WH,zE h3,zE h4])
   _ ≤ δ * 1+1 * δ:=zv
    (mul_le_mul (YT (ZR (yj _ _ _) (by rwa[symmDiff_comm]))) h1 h3 hδ.le)
    (mul_le_mul h2 (YT (ZR (yj _ _ _) (by rwa[symmDiff_comm]))) (WG _) zero_le_one)
   _ = 2 * δ:=by ring
 rw[abs_lt] at el eB eC ⊢;rw[abs_le] at ey;dsimp only[δ] at *;constructor <;> linarith
private lemma qaI {P : zS} (hP : zA P) {N n : ℕ} (eC : N ≤ n) {B : Set ℝ} (hB : yK P N B)
 (k R : ℕ) (eI : R + k ≤ P.r n + 1) :
 (∑ a ∈ range (blockLen P n),|∑ j ∈ range R,((qa P).real (ql P n a j ∩ (qd P)^[k * qc P n] ⁻¹' B) -
    (qa P).real (ql P n a j) * (qa P).real B)|) ≤
  ((k * P.r n + k * (k - 1) / 2 : ℕ) : ℝ) / (blockLen P n : ℝ) + ∫ y, |(((P.r n + 1 : ℕ) : ℝ)⁻¹) *
    (∑ j ∈ range R,(((qf P)^[j * k] ⁻¹' B).indicator (fun _ => (1 : ℝ)) y -
      (qa P).real B))| ∂(qa P) := by
 have :=qo hP;have eh:=yL hB;set d:ℕ:=k*(k-1)/2;set eb:ℕ:=k*P.r n+d
 let ec:ℕ → ℝ:=fun a =>|∑ j∈range R,((qa P).real (ql P n a j∩(qd P)^[k*qc P n] ⁻¹' B) -
    (qa P).real (ql P n a j)*(qa P).real B)|
 let Y:ℝ → ℝ:=fun y =>|(((P.r n+1:ℕ):ℝ)⁻¹)*(∑ j∈range R,
    (((qf P)^[j*k] ⁻¹' B).indicator (fun _=>(1:ℝ)) y-(qa P).real B))|
 have ej:zn Y (qa P):=by
  refine MeasureTheory.Integrable.abs ?_
  refine(Y0 _ (fun j _=>?_)).const_mul _
  exact((Zl (1:ℝ)).indicator (((q2 hP).iterate (j*k)) eh)).sub (Zl _)
 have ew: ∀ a∈(range (blockLen P n)).filter (fun a=>a<eb),ec a≤1/(blockLen P n:ℝ):=by
  intro a ha;have ed:a<blockLen P n:=Z8.mp (ZJ.mp ha).1
  calc
   ec a
     ≤ ∑ j∈range R,|(qa P).real (ql P n a j∩(qd P)^[k*qc P n] ⁻¹' B) -
       (qa P).real (ql P n a j)*(qa P).real B| :=
      abs_sum_le_sum_abs _ _
   _ ≤ ∑ j∈range R,(qa P).real (ql P n a j):=by
    refine Zb (fun j _=>?_)
    have h1:(qa P).real
     (ql P n a j∩(qd P)^[k*qc P n] ⁻¹' B) ≤
     (qa P).real (ql P n a j) :=
     Zj z5
    have h2:(qa P).real (ql P n a j)*(qa P).real B≤(qa P).real (ql P n a j) :=
     mul_le_of_le_one_right Zh qV
    rw[abs_le]
    have eK:0≤(qa P).real
     (ql P n a j∩(qd P)^[k*qc P n] ⁻¹' B) :=
     Zh
    have eH:0≤(qa P).real (ql P n a j)*(qa P).real B :=YQ Zh Zh;exact⟨by linarith,by linarith⟩
   _ ≤ ((P.r n+1:ℕ):ℝ)*((qa P).real (qb P n a)/((P.r n+1:ℕ):ℝ)):=by
    have ex:(R:ℝ)≤((P.r n+1:ℕ):ℝ):=by exact_mod_cast (show R≤P.r n+1 by omega)
    calc
     ∑ j∈range R,(qa P).real (ql P n a j)
       = ∑ j∈range R,(qa P).real (qb P n a)/((P.r n+1:ℕ):ℝ) :=Za rfl (fun j hj =>q0 hP n ed
          (by have :=Z8.mp hj;omega))
     _ = (R:ℝ)*((qa P).real (qb P n a)/((P.r n+1:ℕ):ℝ)):=by rw[sum_const,ZM,nsmul_eq_mul]
     _ ≤ _:=Zp ex (by positivity)
   _ = (qa P).real (qb P n a):=mul_div_cancel₀ _ (by positivity)
   _ ≤ 1/(blockLen P n:ℝ):=ys hP n ed
 have et: ∀ a∈(range (blockLen P n)).filter (fun a=>¬a<eb),
  ec a ≤ ∫ y in qb P n (a-d),Y y ∂(qa P):=by
  intro a ha;have ed:a<blockLen P n:=Z8.mp (ZJ.mp ha).1;have eE:eb≤a:=not_lt.mp (ZJ.mp ha).2
  have ee:a-d<blockLen P n:=by omega
  have eg:(∑ j∈range R,((qa P).real (ql P n a j∩(qd P)^[k*qc P n] ⁻¹' B) -
    (qa P).real (ql P n a j)*(qa P).real B)) =
   ∫ y in qb P n (a-d),(((P.r n+1:ℕ):ℝ)⁻¹)*(∑ j∈range R,
      (((qf P)^[j*k] ⁻¹' B).indicator (fun _=>(1:ℝ)) y-(qa P).real B)) ∂(qa P):=by
   have es: ∀ j∈range R,(qa P).real
     (ql P n a j∩(qd P)^[k*qc P n] ⁻¹' B) -
     (qa P).real (ql P n a j)*(qa P).real B =
    (((P.r n+1:ℕ):ℝ)⁻¹)*(∫ y in qb P n (a-d),(((qf P)^[j*k] ⁻¹' B).indicator (fun _=>(1:ℝ)) y -
       (qa P).real B) ∂(qa P)):=by
    intro j hj;have eJ:j<R:=Z8.mp hj;have el:j+k≤P.r n:=by omega
    have ez:k*j≤k*P.r n:=Z1 k (by omega)
    have eA:k*j+d≤a:=by omega
    have h1:=qa0 hP ed el eA (B:=B)
    have h2:(qa P).real (ql P n a j)=(qa P).real (ql P n (a-(k*j+d)) (j+k)):=by
     rw[q0 hP n ed (by omega),q0 hP n (by omega) el,qm hP n ed,qm hP n (by omega)]
    rw[h1,h2,qdr hP eC hB (by omega) el]
    congr 1;have ef:a-(k*j+d)=(a-d)-j*k:=by rw[Nat.mul_comm j k];omega
    have h3:=qaZ hP (n:=n) (a:=a-d) (s:=j*k) (by rw[Nat.mul_comm];omega) ee eh
    have h4:(qa P).real (qb P n (a-(k*j+d)))=(qa P).real (qb P n (a-d)):=by
     rw[qm hP n (by omega),qm hP n ee]
    rw[h4,ef,h3,z_ (((Zl (1:ℝ)).indicator (((q2 hP).iterate (j*k)) eh)).integrableOn)
      ((Zl _).integrableOn),
     Xu,smul_eq_mul]
   have en:=Y1 (range R)
    (μ:=(qa P).restrict (qb P n (a-d)))
    (f:=fun j y=>((qf P)^[j*k] ⁻¹' B).indicator (fun _=>(1:ℝ)) y-(qa P).real B)
    (fun j _=>(((Zl (1:ℝ)).indicator (((q2 hP).iterate (j*k)) eh)).sub (Zl _)).integrableOn)
   rw[Finset.sum_congr rfl es,←Finset.mul_sum,←en,←Y2]
  dsimp only[ec,Y];rw[eg,←norm_eq_abs]
  exact(W5 _).trans (le_of_eq (by
   refine z1 (zm (fun y =>norm_eq_abs _))))
 rw[←sum_filter_add_sum_filter_not (range (blockLen P n)) (fun a=>a<eb) ec]
 have h1:(∑ a∈(range (blockLen P n)).filter (fun a=>a<eb),ec a)≤(eb:ℝ)/(blockLen P n:ℝ):=by
  have eu:((range (blockLen P n)).filter (fun a=>a<eb)).card≤eb:=by
   calc
    ((range (blockLen P n)).filter (fun a=>a<eb)).card
      ≤ (range eb).card :=Zd (fun a ha=>Z8.mpr (ZJ.mp ha).2)
    _ = eb:=ZM eb
  calc
   (∑ a∈(range (blockLen P n)).filter (fun a=>a<eb),ec a)
     ≤ ∑ _a∈(range (blockLen P n)).filter (fun a=>a<eb),(1/(blockLen P n:ℝ)):=Zb ew
   _ = (((range (blockLen P n)).filter (fun a=>a<eb)).card:ℝ) *
    (1/(blockLen P n:ℝ)):=by rw[sum_const,nsmul_eq_mul]
   _ ≤ (eb:ℝ)*(1/(blockLen P n:ℝ)) :=Zp (Zs.mpr eu) (by positivity)
   _ = (eb:ℝ)/(blockLen P n:ℝ):=mul_one_div _ _
 have h2:(∑ a∈(range (blockLen P n)).filter (fun a=>¬a<eb),ec a) ≤ ∫ y,Y y ∂(qa P):=by
  set hi:=(range (blockLen P n)).filter (fun a=>¬a<eb)
  have ey:hi.image (fun a=>a-d)⊆range (blockLen P n):=by
   intro b hb;obtain⟨a,ha,rfl⟩:=XG.mp hb;have ed:=Z8.mp (ZJ.mp ha).1;exact Z8.mpr (by omega)
  have ev:InjOn (fun a=>a-d) (hi:Set ℕ):=by
   intro ek eo ei er eB;have eL:eb≤ek:=not_lt.mp (ZJ.mp eo).2;have eG:eb≤ei:=not_lt.mp (ZJ.mp er).2
   have :d≤eb:=Nat.le_add_left _ _;have eF:ek-d=ei-d:=eB;omega
  have eD:=(qz P hP.m_le (Ya hP) (Yb hP) n).2
  calc
   ∑ a∈hi,ec a ≤ ∑ a∈hi,∫ y in qb P n (a-d),Y y ∂(qa P) :=Zb et
   _ = ∑ b∈hi.image (fun a=>a-d),∫ y in qb P n b,Y y ∂(qa P) :=(XK (f:=fun b=>∫ y in qb P n b,
     Y y ∂(qa P)) ev).symm
   _ = ∫ y in (⋃ b∈hi.image (fun a=>a-d),qb P n b),Y y ∂(qa P) :=
    (integral_biUnion_finset (hi.image (fun a=>a-d)) (fun _ _=>qA P n _)
     (eD.subset (fun b hb=>ZK.mpr (ey hb)))
     (fun _ _=>ej.integrableOn)).symm
   _ ≤ ∫ y,Y y ∂(qa P) :=setIntegral_le_integral ej
     (zm (fun _=>WG _))
 exact zv h1 h2
private lemma qbN {P : zS} (hP : zA P)
 (n : ℕ) {a : ℕ} (ha : a < blockLen P n) {E : Set ℝ} (hE : zi E) :
 (qa P).real (qb P n a ∩ E) - (qa P).real (qb P n a) * (qa P).real E = ∑ j ∈ range (P.r n + 1),
   ((qa P).real (ql P n a j ∩ E) - (qa P).real (ql P n a j) * (qa P).real E) := by
 have :=qo hP;have ef:XX (↑(↑(range (P.r n+1))):Set ℕ) (ql P n a):=by
  intro ed eb ec Y ee;have h1:=y9 P hP.m_le (Ya hP) (Yb hP) n (Vi.mp (Z8.mp eb)) ha
  have h2:=y9 P hP.m_le (Ya hP) (Yb hP) n (Vi.mp (Z8.mp Y)) ha
  change Disjoint (ql P n a ed) (ql P n a ec);rw[h1,h2];exact qbm _ _ (qS P (n+1)) ee
 have eg:XX (↑(↑(range (P.r n+1))):Set ℕ)
  (fun j=>ql P n a j∩E) :=
  fun ed eb ec Y ee=>(ef eb Y ee).mono z5 z5
 have hu:=qC P hP.m_le (Ya hP) (Yb hP) n ha
 rw[Finset.sum_sub_distrib,←Finset.sum_mul,←measureReal_biUnion_finset ef (fun j _=>qA P (n+1) _),
  ← measureReal_biUnion_finset eg (fun j _=>(qA P (n+1) _).inter hE),
  ← Set.iUnion₂_inter,←hu]
private lemma y2 {P : zS} (Y : zA P) {k : ℕ} (hk : 1 ≤ k) (es : IsErgodicFor ((qd P)^[k]) (qa P)) :
 q7 P (fun n => k * qc P n) := by
 have :=qo Y;have ej:=qbV Y es;intro N B hB;have ed:=yL hB;have ew:=qU Y
 have et:=(qch ej ed).comp (y4 (Ye Y))
 have eg:Tendsto (fun n=>(2*(k:ℝ))/((P.r n+1:ℕ):ℝ))
  atTop (nhds 0):=by
  have h1:Tendsto (fun n=>((P.r n+1:ℕ):ℝ)) atTop atTop :=
   tendsto_natCast_atTop_atTop.comp (y4 (Ye Y))
  simpa[div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp h1).const_mul (2*(k:ℝ))
 have ec:Tendsto
  (fun n=>((k*P.r n+k*(k-1)/2:ℕ):ℝ)/(blockLen P n:ℝ))
  atTop (nhds 0):=by
  have h1:Tendsto (fun n=>(P.r n:ℝ)/(blockLen P n:ℝ))
   atTop (nhds 0) :=
   YW (fun _=>by positivity) (fun n=>by
    have ez:(1:ℝ)≤(P.r n:ℝ):=by exact_mod_cast (show 1≤P.r n by have :=(Ya Y) n;omega)
    rw[div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (qi P Y.m_le (Ya Y) (Yb Y) n))]
    exact le_self_pow₀ ez (by omega)) (Yd Y)
  have h2:=(h1.const_mul (k:ℝ)).add ((yR Y).tendsto_atTop_zero.const_mul (((k*(k-1)/2:ℕ):ℝ)))
  convert h2 using 1
  · ext n;push_cast;ring
  · simp
 obtain⟨eu,el⟩:=(Xo.mp (Ye Y)) k
 refine WS
  (zm (fun _=>Zc (fun _ _=>WG _)))
  ((ZU (max N eu)).mono (fun n hn=>?_))
  (by have h:=(ec.add et).add eg;simp only[add_zero] at h;exact h)
 have ey:N≤n:=ZP (ZS _ _) hn;have eE:k≤P.r n:=el n (ZP (ZT _ _) hn);set R:ℕ:=P.r n+1-k
 have ef: ∀ a∈range (blockLen P n),|(qa P).real (qb P n a∩(qd P)^[k*qc P n] ⁻¹' B) -
   (qa P).real (qb P n a)*(qa P).real B| ≤
  |∑ j∈range R,((qa P).real (ql P n a j∩(qd P)^[k*qc P n] ⁻¹' B) -
    (qa P).real (ql P n a j)*(qa P).real B)| +
  (k:ℝ)*((qa P).real (qb P n a)/((P.r n+1:ℕ):ℝ)):=by
  intro a ha;have ei:a<blockLen P n:=Z8.mp ha;have eb:P.r n+1=R+k:=by omega
  have eh:(qa P).real ((qd P)^[k*qc P n] ⁻¹' B)=(qa P).real B:=by
   simp only[MeasureTheory.measureReal_def,(ew.iterate _).measure_preimage ed.nullMeasurableSet]
  rw[←eh,qbN Y n ei ((ew.iterate _).measurable ed),eh]
  conv_lhs=>rw[eb]
  rw[sum_range_add];refine(abs_add_le _ _).trans (zu ?_ _)
  refine(abs_sum_le_sum_abs _ _).trans ?_
  calc
   ∑ i∈range k,|(qa P).real (ql P n a (R+i)∩(qd P)^[k*qc P n] ⁻¹' B) -
     (qa P).real (ql P n a (R+i))*(qa P).real B|
     ≤ ∑ i∈range k,(qa P).real (ql P n a (R+i)):=by
      refine Zb (fun i _=>?_)
      have h1:(qa P).real
       (ql P n a (R+i)∩(qd P)^[k*qc P n] ⁻¹' B) ≤
       (qa P).real (ql P n a (R+i)) :=
       Zj z5
      have h2:(qa P).real (ql P n a (R+i))*(qa P).real B≤(qa P).real (ql P n a (R+i)) :=
       mul_le_of_le_one_right Zh qV
      rw[abs_le];constructor
      · linarith [MeasureTheory.measureReal_nonneg (μ:=qa P)
         (s:=ql P n a (R+i)∩(qd P)^[k*qc P n] ⁻¹' B)]
      · linarith [mul_nonneg (MeasureTheory.measureReal_nonneg (μ:=qa P) (s:=ql P n a (R+i)))
         (Zh (μ:=qa P) (s:=B))]
   _ = (k:ℝ)*((qa P).real (qb P n a)/((P.r n+1:ℕ):ℝ)):=by
    rw[Finset.sum_congr rfl (fun i hi =>q0 Y n ei (by have :=Z8.mp hi;omega)),
     sum_const,ZM,nsmul_eq_mul]
 have ek:(∑ a∈range (blockLen P n),(k:ℝ)*((qa P).real (qb P n a)/((P.r n+1:ℕ):ℝ))) ≤
  (k:ℝ)/((P.r n+1:ℕ):ℝ):=by
  rw[←Finset.mul_sum,←Finset.sum_div]
  have ee:(∑ a∈range (blockLen P n),(qa P).real (qb P n a))≤1:=by
   rw[←measureReal_biUnion_finset (qz P Y.m_le (Ya Y) (Yb Y) n).2 (fun a _=>qA P n a)]
   exact qV
  calc
   (k:ℝ)*((∑ a∈range (blockLen P n),(qa P).real (qb P n a))/((P.r n+1:ℕ):ℝ))
     ≤ (k:ℝ)*(1/((P.r n+1:ℕ):ℝ)) :=Zo (Zn ee (by positivity))
       (by positivity)
   _ = (k:ℝ)/((P.r n+1:ℕ):ℝ):=mul_one_div _ _
 have er:(∫ y,|(((P.r n+1:ℕ):ℝ)⁻¹)*(∑ j∈range R,
   (((qf P)^[j*k] ⁻¹' B).indicator (fun _=>(1:ℝ)) y-(qa P).real B))| ∂(qa P)) ≤
  (∫ y,|(((P.r n+1:ℕ):ℝ)⁻¹)*(∑ j∈range (P.r n+1),
    (((qf P)^[k])^[j] ⁻¹' B).indicator (fun _=>(1:ℝ)) y) -
   (qa P).real B| ∂(qa P)) +
  (k:ℝ)/((P.r n+1:ℕ):ℝ):=by
  have eA: ∀ y:ℝ,|(((P.r n+1:ℕ):ℝ)⁻¹)*(∑ j∈range R,
     (((qf P)^[j*k] ⁻¹' B).indicator (fun _=>(1:ℝ)) y-(qa P).real B))| ≤
   |(((P.r n+1:ℕ):ℝ)⁻¹)*(∑ j∈range (P.r n+1),
     (((qf P)^[k])^[j] ⁻¹' B).indicator (fun _=>(1:ℝ)) y) -
    (qa P).real B| +
   (k:ℝ)/((P.r n+1:ℕ):ℝ):=by
   intro y
   have eo:(((P.r n+1:ℕ):ℝ)⁻¹)*(∑ j∈range (P.r n+1),
     (((qf P)^[k])^[j] ⁻¹' B).indicator (fun _=>(1:ℝ)) y) -
    (qa P).real B =
    (((P.r n+1:ℕ):ℝ)⁻¹)*(∑ j∈range (P.r n+1),(((qf P)^[j*k] ⁻¹' B).indicator (fun _=>(1:ℝ)) y -
       (qa P).real B)):=by
    have ex: ∀ j,((qf P)^[k])^[j]=(qf P)^[j*k]:=by intro j;rw[←XD,Nat.mul_comm]
    simp_rw[ex,Finset.sum_sub_distrib,sum_const,Finset.card_range,nsmul_eq_mul,mul_sub];congr 1
    have eF:((P.r n+1:ℕ):ℝ)≠0:=by positivity
    field_simp
   have eb:P.r n+1=R+k:=by omega
   rw[eo];conv_rhs=>rw[eb]
   rw[sum_range_add,mul_add]
   set u:=(((P.r n+1:ℕ):ℝ)⁻¹) * ∑ j∈range R,(((qf P)^[j*k] ⁻¹' B).indicator (fun _=>(1:ℝ)) y -
      (qa P).real B)
   set v:=(((P.r n+1:ℕ):ℝ)⁻¹) * ∑ i∈range k,(((qf P)^[(R+i)*k] ⁻¹' B).indicator (fun _=>(1:ℝ)) y -
      (qa P).real B)
   have hv : |v| ≤ (k:ℝ)/((P.r n+1:ℕ):ℝ):=by
    dsimp only[v];rw[WH,zE (by positivity),inv_mul_eq_div]
    refine Zn ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
    calc
     ∑ i∈range k,|((qf P)^[(R+i)*k] ⁻¹' B).indicator (fun _=>(1:ℝ)) y-(qa P).real B|
       ≤ ∑ _i∈range k,(1:ℝ):=by
        refine Zb (fun i _=>?_)
        have eG:0≤(qa P).real B:=Zh;have eH:(qa P).real B≤1:=qV;by_cases hm:y∈(qf P)^[(R+i)*k] ⁻¹' B
        · rw[Z3 hm,abs_le];constructor <;> linarith
        · rw[Z4 hm,abs_le];constructor <;> linarith
     _ = (k:ℝ):=by simp
   have eD : |u| ≤ |u+v| + |v|:=by
    have :=abs_sub_le u (u+v) 0;rw[sub_zero,sub_zero,show u-(u+v) = -v from by ring,abs_neg] at this
    linarith
   have en : |u| ≤ |u+v| + (k:ℝ)/((P.r n+1:ℕ):ℝ):=by linarith
   dsimp only[u,v] at en;rwa[←eb]
  have eB:zn (fun y =>|(((P.r n+1:ℕ):ℝ)⁻¹)*(∑ j∈range R,
     (((qf P)^[j*k] ⁻¹' B).indicator (fun _=>(1:ℝ)) y-(qa P).real B))|) (qa P) :=
   (((Y0 _ (fun j _ =>((Zl (1:ℝ)).indicator (((q2 Y).iterate (j*k)) ed)).sub
     (Zl _))).const_mul _)).norm
  have ev:zn (fun y =>|(((P.r n+1:ℕ):ℝ)⁻¹)*(∑ j∈range (P.r n+1),
     (((qf P)^[k])^[j] ⁻¹' B).indicator (fun _=>(1:ℝ)) y) -
    (qa P).real B|) (qa P) :=
   (((Y0 _ (fun j _ =>(Zl (1:ℝ)).indicator ((((q2 Y).iterate k).iterate j) ed))).const_mul _).sub
    (Zl _)).norm
  calc
   (∫ y,|(((P.r n+1:ℕ):ℝ)⁻¹)*(∑ j∈range R,(((qf P)^[j*k] ⁻¹' B).indicator (fun _=>(1:ℝ)) y -
      (qa P).real B))| ∂(qa P))
     ≤ ∫ y,(|(((P.r n+1:ℕ):ℝ)⁻¹)*(∑ j∈range (P.r n+1),
       (((qf P)^[k])^[j] ⁻¹' B).indicator (fun _=>(1:ℝ)) y) -
      (qa P).real B| + (k:ℝ)/((P.r n+1:ℕ):ℝ)) ∂(qa P) :=
      Zf eB (ev.add (Zl _)) eA
   _ = _:=by
    rw[MeasureTheory.integral_add ev (MeasureTheory.integrable_const _),
     integral_const,probReal_univ,one_smul]
 have eC:=qaI Y ey hB k R (by omega)
 calc
  ∑ a∈range (blockLen P n),|(qa P).real (qb P n a∩(qd P)^[k*qc P n] ⁻¹' B) -
    (qa P).real (qb P n a)*(qa P).real B|
    ≤ (∑ a∈range (blockLen P n),|∑ j∈range R,((qa P).real
       (ql P n a j∩(qd P)^[k*qc P n] ⁻¹' B) -
       (qa P).real (ql P n a j)*(qa P).real B)|) +
     (∑ a∈range (blockLen P n),(k:ℝ)*((qa P).real (qb P n a)/((P.r n+1:ℕ):ℝ))):=by
     rw[←z8];exact Zb ef
  _ ≤ ((k*P.r n+k*(k-1)/2:ℕ):ℝ)/(blockLen P n:ℝ)+(∫ y,|(((P.r n+1:ℕ):ℝ)⁻¹)*(∑ j∈range (P.r n+1),
     (((qf P)^[k])^[j] ⁻¹' B).indicator (fun _=>(1:ℝ)) y) -
    (qa P).real B| ∂(qa P)) +
   (2*(k:ℝ))/((P.r n+1:ℕ):ℝ):=by
   have :(k:ℝ)/((P.r n+1:ℕ):ℝ)+(k:ℝ)/((P.r n+1:ℕ):ℝ)=(2*(k:ℝ))/((P.r n+1:ℕ):ℝ):=by ring
   linarith
private lemma qcC {P : zS} (hP : zA P) {k : ℕ} (hk : 1 ≤ k) : IsErgodicFor ((qd P)^[k]) (qa P) := by
 have :=qo hP;have eh:=qU hP;have eg:y5 P (qc P):=by
  have hu:=y2 hP (le_rfl:1≤1) (by simpa using qcB hP)
  simpa using yn hP hu
 refine⟨eh.iterate k,fun E hE ed=>?_⟩
 have eb: ∀ m:ℕ,(qd P)^[m] ⁻¹' E=(qd P)^[m % k] ⁻¹' E:=by
  intro m;have ev:m=m % k+k*(m/k):=(Nat.mod_add_div m k).symm
  conv_lhs=>rw[ev]
  have ej: ∀ q:ℕ,(qd P)^[k*q] ⁻¹' E=E:=by
   intro q
   induction q with
   | zero=>rfl
   | succ q ih =>
    rw[Nat.mul_succ,Nat.add_comm,iterate_add,preimage_comp,ed,ih]
  rw[Nat.add_comm,iterate_add,preimage_comp,ej]
 have en:∃ u<k,∃ᶠ n in atTop,qc P n % k=u:=by
  by_contra ek;push Not at ek
  have el: ∀ u∈range k,∀ᶠ n in atTop,qc P n % k≠u :=fun u hu=>ek u (Z8.mp hu)
  have ee: ∀ᶠ n in atTop,∀ u∈range k,qc P n % k≠u :=qbp el;obtain⟨n,hn⟩:=ee.exists
  exact hn (qc P n % k) (Z8.mpr (Vg _ (by omega))) rfl
 obtain⟨u,_,ef⟩:=en;set A:Set ℝ:=(qd P)^[u] ⁻¹' E;have et:zi A:=(eh.iterate u).measurable hE
 have ei:(qa P).real A=(qa P).real E:=by
  simp only[A,MeasureTheory.measureReal_def,(eh.iterate u).measure_preimage hE.nullMeasurableSet]
 have ec:=eg A E et hE;have Y:∃ᶠ n in atTop,(qa P).real (A∩(qd P)^[qc P n] ⁻¹' E)=(qa P).real E:=by
  refine ef.mono (fun n hn=>?_)
  rw[eb (qc P n),hn,inter_self,ei]
 have ex:(qa P).real E=(qa P).real E*(qa P).real E:=by
  rw[ei] at ec;by_contra es;set d:=|(qa P).real E-(qa P).real E*(qa P).real E|
  have hd:0<d:=abs_pos.mpr (sub_ne_zero.mpr es);have eo:=(zD.mp ec) (d/2) (YV hd);obtain⟨N,hN⟩:=eo
  rw[frequently_atTop] at Y;obtain⟨n,hn,er⟩:=Y N;have eu:=hN n hn;rw[er,Z5] at eu;linarith
 have :(qa P).real E*((qa P).real E-1)=0:=by linarith
 rcases mul_eq_zero.mp this with h0 | h1
 · exact Or.inl ((measureReal_eq_zero_iff (h:=ZW _ _)).mp h0)
 · right
   rw[prob_compl_eq_zero_iff hE];have ew:(qa P E).toReal=(1:ENNReal).toReal:=by
    simpa[Zg] using (show (qa P).real E=1 by linarith)
   exact(toReal_eq_toReal_iff' (ZW _ _) one_ne_top).mp ew
private lemma yc {P : zS} (Y : zA P) : Tendsto (fun n => (elevOffset P n : ℝ) / (blockLen P n : ℝ))
  atTop (nhds 0) :=
 YW (fun _=>by positivity)
  (fun n=>Zn (by exact_mod_cast Nat.le_add_right (elevOffset P n) (P.r n)) (zz _))
  (Yg Y).tendsto_atTop_zero
private lemma qbr {P : zS} (hP : zA P) : q7 P (blockLen P) := by
 have :=qo hP;have eo:q7 P (qc P):=by simpa using y2 hP (le_rfl:1≤1) (by simpa using qcB hP)
 intro N B hB
 refine YW
  (fun _=>Zc (fun _ _=>WG _))
  (fun n=>?_)
  (by simpa using (yc hP).add (eo N B hB))
 set C:=elevOffset P n
 let Y:ℕ → ℝ:=fun a =>|(qa P).real (qb P n a∩(qd P)^[blockLen P n] ⁻¹' B) -
   (qa P).real (qb P n a)*(qa P).real B|
 let eb:ℕ → ℝ:=fun b =>|(qa P).real (qb P n b∩(qd P)^[qc P n] ⁻¹' B) -
   (qa P).real (qb P n b)*(qa P).real B|
 rw[←sum_filter_add_sum_filter_not (range (blockLen P n)) (fun a=>a<C) Y]
 have h1:(∑ a∈(range (blockLen P n)).filter (fun a=>a<C),Y a)≤(C:ℝ)/(blockLen P n:ℝ):=by
  have eu: ∀ a∈(range (blockLen P n)).filter (fun a=>a<C),Y a≤1/(blockLen P n:ℝ):=by
   intro a ha;have ec:a<blockLen P n:=Z8.mp (ZJ.mp ha).1;have ei:Y a≤(qa P).real (qb P n a):=by
    dsimp only[Y]
    have ew:(qa P).real (qb P n a∩(qd P)^[blockLen P n] ⁻¹' B)≤(qa P).real (qb P n a) :=Zj z5
    have ex:(qa P).real (qb P n a)*(qa P).real B≤(qa P).real (qb P n a) :=
     mul_le_of_le_one_right Zh qV
    rw[abs_le];constructor
    · linarith [MeasureTheory.measureReal_nonneg (μ:=qa P)
       (s:=qb P n a∩(qd P)^[blockLen P n] ⁻¹' B)]
    · linarith [mul_nonneg (MeasureTheory.measureReal_nonneg (μ:=qa P)
       (s:=qb P n a)) (Zh (μ:=qa P) (s :=B))]
   exact ei.trans (ys hP n ec)
  have ej:((range (blockLen P n)).filter (fun a=>a<C)).card≤C :=
   (Zd (fun a ha=>Z8.mpr (ZJ.mp ha).2)).trans (le_of_eq (ZM C))
  calc
   ∑ a∈(range (blockLen P n)).filter (fun a=>a<C),Y a
     ≤ ∑ _a∈(range (blockLen P n)).filter (fun a=>a<C),(1/(blockLen P n:ℝ)):=Zb eu
   _ = (((range (blockLen P n)).filter (fun a=>a<C)).card:ℝ) *
    (1/(blockLen P n:ℝ)):=by rw[sum_const,nsmul_eq_mul]
   _ ≤ (C:ℝ)/(blockLen P n:ℝ):=by rw[mul_one_div];exact Zn (by exact_mod_cast ej) (zz _)
 have h2:(∑ a∈(range (blockLen P n)).filter (fun a=>¬a<C),Y a) ≤ ∑ b∈range (blockLen P n),eb b:=by
  set hi:=(range (blockLen P n)).filter (fun a=>¬a<C)
  have er: ∀ a∈hi,Y a=eb (a-C):=by
   intro a ha;have ec:a<blockLen P n:=Z8.mp (ZJ.mp ha).1;have es:C≤a:=not_lt.mp (ZJ.mp ha).2
   dsimp only[Y,eb]
   have ef:(qa P).real
    (qb P n (a-C)∩(qd P)^[qc P n] ⁻¹' B) =
    (qa P).real (qb P n a∩(qd P)^[blockLen P n] ⁻¹' B):=by
    have et:qc P n=C+blockLen P n:=by simp[qc,C,Nat.add_comm]
    have en:(qd P)^[qc P n] ⁻¹' B=(qd P)^[C] ⁻¹' ((qd P)^[blockLen P n] ⁻¹' B):=by
     rw[et,Nat.add_comm,iterate_add,preimage_comp]
    rw[en,qH hP (by omega:a-C+C<blockLen P n),Z0 es]
   have hm:(qa P).real (qb P n (a-C))=(qa P).real (qb P n a):=by rw[qm hP n (by omega),qm hP n ec]
   rw[ef,hm]
  have ek:InjOn (fun a=>a-C) (hi:Set ℕ):=by
   intro ee eg ed eh h;have ey:C≤ee:=not_lt.mp (ZJ.mp eg).2;have ev:C≤ed:=not_lt.mp (ZJ.mp eh).2
   have h':ee-C=ed-C:=h;omega
  have el:hi.image (fun a=>a-C)⊆range (blockLen P n):=by
   intro b hb;obtain⟨a,ha,rfl⟩:=XG.mp hb;have :=Z8.mp (ZJ.mp ha).1;exact Z8.mpr (by omega)
  rw[Za rfl er,←XK ek];exact sum_le_sum_of_subset_of_nonneg el (fun _ _ _=>WG _)
 exact zv h1 h2
private lemma qaG {P : zS} (Y : zA P) (n a t : ℕ) (B : Set ℝ) :
 |(qa P).real (qb P n a ∩ (qd P)^[t] ⁻¹' B) - (qa P).real (qb P n a) * (qa P).real B| ≤
  (qa P).real (qb P n a) := by
 have :=qo Y;have h1:(qa P).real (qb P n a∩(qd P)^[t] ⁻¹' B)≤(qa P).real (qb P n a) :=Zj z5
 have h2:(qa P).real (qb P n a)*(qa P).real B≤(qa P).real (qb P n a) :=
  mul_le_of_le_one_right Zh qV
 rw[abs_le];constructor
 · linarith [MeasureTheory.measureReal_nonneg (μ:=qa P) (s:=qb P n a∩(qd P)^[t] ⁻¹' B)]
 · linarith [mul_nonneg (MeasureTheory.measureReal_nonneg (μ:=qa P)
    (s:=qb P n a)) (Zh (μ:=qa P) (s:=B))]
private lemma qbs {P : zS} (hP : zA P) (n k z : ℕ) (hz : z < qc P n) (B : Set ℝ) :
 (∑ a ∈ range (blockLen P n),|(qa P).real (qb P n a ∩ (qd P)^[k * qc P n + z] ⁻¹' B) -
   (qa P).real (qb P n a) * (qa P).real B|) ≤
  (∑ b ∈ range (blockLen P n),|(qa P).real (qb P n b ∩ (qd P)^[k * qc P n] ⁻¹' B) -
    (qa P).real (qb P n b) * (qa P).real B|) +
  (elevOffset P n : ℝ) / (blockLen P n : ℝ) +
  (∑ b ∈ range (blockLen P n),|(qa P).real (qb P n b ∩ (qd P)^[(k + 1) * qc P n] ⁻¹' B) -
    (qa P).real (qb P n b) * (qa P).real B|) := by
 let f:ℕ → ℕ → ℝ:=fun s a =>|(qa P).real (qb P n a∩(qd P)^[s] ⁻¹' B) -
   (qa P).real (qb P n a)*(qa P).real B|
 set t:=k*qc P n+z;set ed:=(range (blockLen P n)).filter (fun a=>a+z<blockLen P n)
 set Y:=(range (blockLen P n)).filter (fun a=>¬a+z<blockLen P n∧a+z<qc P n)
 set eb:=(range (blockLen P n)).filter (fun a=>qc P n≤a+z)
 have es:(∑ a∈range (blockLen P n),f t a)=(∑ a∈ed,f t a)+(∑ a∈Y,f t a)+(∑ a∈eb,f t a):=by
  rw[←sum_filter_add_sum_filter_not (range (blockLen P n)) (fun a=>a+z<blockLen P n) (f t)]
  set eh:=(range (blockLen P n)).filter (fun a=>¬a+z<blockLen P n)
  rw[←sum_filter_add_sum_filter_not eh (fun a=>a+z<qc P n) (f t)]
  have h2:eh.filter (fun a=>a+z<qc P n)=Y:=filter_filter _ _ _
  have h3:eh.filter (fun a=>¬a+z<qc P n)=eb:=by
   ext a;simp only[eh,eb,ZJ];have :blockLen P n≤qc P n:=Nat.le_add_right _ _
   exact⟨fun ⟨⟨h1,_⟩,h3⟩=>⟨h1,by omega⟩,fun ⟨h1,h2⟩=>⟨⟨h1,by omega⟩,by omega⟩⟩
  rw[h2,h3,add_assoc]
 have eA:(∑ a∈ed,f t a) ≤ ∑ b∈range (blockLen P n),f (k*qc P n) b:=by
  have er: ∀ a∈ed,f t a=f (k*qc P n) (a+z):=by
   intro a ha;have et:a+z<blockLen P n:=(ZJ.mp ha).2;have ei:a<blockLen P n:=Z8.mp (ZJ.mp ha).1
   dsimp only[f];have ek:(qd P)^[t] ⁻¹' B=(qd P)^[z] ⁻¹' ((qd P)^[k*qc P n] ⁻¹' B):=by
    dsimp only[t];rw[iterate_add,preimage_comp]
   rw[ek,qH hP et,qm hP n ei,qm hP n et]
  have ec:InjOn (fun a=>a+z) (ed:Set ℕ):=fun _ _ _ _ h=>Nat.add_right_cancel h
  have ee:ed.image (fun a=>a+z)⊆range (blockLen P n):=by
   intro b hb;obtain⟨a,ha,rfl⟩:=XG.mp hb;exact Z8.mpr (ZJ.mp ha).2
  rw[Za rfl er,←XK ec];exact sum_le_sum_of_subset_of_nonneg ee (fun _ _ _=>WG _)
 have ey:(∑ a∈Y,f t a)≤(elevOffset P n:ℝ)/(blockLen P n:ℝ):=by
  have en:Y.card≤elevOffset P n:=by
   have ee:Y.image (fun a=>a+z-blockLen P n)⊆range (elevOffset P n):=by
    intro c hc;obtain⟨a,ha,rfl⟩:=XG.mp hc;have ex:=(ZJ.mp ha).2
    have :qc P n=blockLen P n+elevOffset P n:=rfl;exact Z8.mpr (by omega)
   have ec:InjOn (fun a=>a+z-blockLen P n) (Y:Set ℕ):=by
    intro el ef ej eg h;have h1:=(ZJ.mp ef).2.1;have h2:=(ZJ.mp eg).2.1
    have h':el+z-blockLen P n=ej+z-blockLen P n:=h;omega
   calc
    Y.card=(Y.image (fun a=>a+z-blockLen P n)).card :=(card_image_of_injOn ec).symm
    _ ≤ (range (elevOffset P n)).card:=Zd ee
    _ = elevOffset P n:=ZM _
  calc
   ∑ a∈Y,f t a
     ≤ ∑ _a∈Y,(1/(blockLen P n:ℝ)) :=Zb (fun a ha=>(qaG hP n a t B).trans
       (ys hP n (Z8.mp (ZJ.mp ha).1)))
   _ = (Y.card:ℝ)*(1/(blockLen P n:ℝ)):=by rw[sum_const,nsmul_eq_mul]
   _ ≤ (elevOffset P n:ℝ)/(blockLen P n:ℝ):=by
    rw[mul_one_div];exact Zn (by exact_mod_cast en) (zz _)
 have ew:(∑ a∈eb,f t a) ≤ ∑ b∈range (blockLen P n),f ((k+1)*qc P n) b:=by
  have er: ∀ a∈eb,f t a=f ((k+1)*qc P n) (a+z-qc P n):=by
   intro a ha;have ei:a<blockLen P n:=Z8.mp (ZJ.mp ha).1;have ez:qc P n≤a+z:=(ZJ.mp ha).2
   set b:=a+z-qc P n;have eu:b<blockLen P n:=by omega
   have ev:b+(qc P n-z)=a:=by omega
   dsimp only[f];have eo:(k+1)*qc P n=(qc P n-z)+t:=by dsimp only[t];rw[Nat.succ_mul];omega
   have ek:(qd P)^[(k+1)*qc P n] ⁻¹' B=(qd P)^[qc P n-z] ⁻¹' ((qd P)^[t] ⁻¹' B):=by
    rw[eo,Nat.add_comm,iterate_add,preimage_comp]
   rw[ek,qH hP (by omega:b+(qc P n-z)<blockLen P n),ev,qm hP n ei,qm hP n eu]
  have ec:InjOn (fun a=>a+z-qc P n) (eb:Set ℕ):=by
   intro el ef ej eg h;have h1:=(ZJ.mp ef).2;have h2:=(ZJ.mp eg).2
   have h':el+z-qc P n=ej+z-qc P n:=h;omega
  have ee:eb.image (fun a=>a+z-qc P n)⊆range (blockLen P n):=by
   intro b hb;obtain⟨a,ha,rfl⟩:=XG.mp hb;have ei:=Z8.mp (ZJ.mp ha).1;exact Z8.mpr (by omega)
  rw[Za rfl er,←XK ec];exact sum_le_sum_of_subset_of_nonneg ee (fun _ _ _=>WG _)
 rw[es];linarith
private lemma qaW {P : zS} (hP : zA P) (K : ℕ) (_hK : 1 ≤ K) {t : ℕ → ℕ} (ht : ∀ᶠ n in atTop,
  qc P n ≤ t n ∧ t n < (K + 1) * qc P n) :
 y5 P t := by
 have eb:q7 P t:=by
  intro N B hB
  let F:ℕ → ℕ → ℝ:=fun q n =>∑ b∈range (blockLen P n),
    |(qa P).real (qb P n b∩(qd P)^[q*qc P n] ⁻¹' B)-(qa P).real (qb P n b)*(qa P).real B|
  let G:ℕ → ℝ:=fun n =>2*(∑ q∈Finset.Icc 1 (K+1),F q n)+(elevOffset P n:ℝ)/(blockLen P n:ℝ)
  have hG:Tendsto G atTop (nhds 0):=by
   have ee:Tendsto (fun n=>∑ q∈Finset.Icc 1 (K+1),F q n)
    atTop (nhds 0):=by
    simpa using tendsto_finsetSum (Finset.Icc 1 (K+1)) (fun q hq =>y2 hP (X0.mp hq).1
      (qcC hP (X0.mp hq).1) N B hB)
   simpa[G] using (ee.const_mul 2).add (yc hP)
  refine WS
   (zm (fun _=>Zc (fun _ _=>WG _)))
   (ht.mono (fun n ⟨hlo,hhi⟩=>?_)) hG
  have Y:0<qc P n :=Yw (qi P hP.m_le (Ya hP) (Yb hP) n) _;set q:=t n/qc P n;set z:=t n % qc P n
  have eg:1≤q:=(Nat.le_div_iff_mul_le Y).mpr (by simpa using hlo)
  have ej:q≤K:=by have :q<K+1:=(Nat.div_lt_iff_lt_mul Y).mpr hhi;omega
  have hz:z<qc P n:=Vg _ Y;have ed:t n=q*qc P n+z:=by
   have ec:=Yp (t n) (qc P n);rw[Nat.mul_comm] at ec;exact ec.symm
  have ei:=qbs hP n q z hz B;rw[←ed] at ei
  have eh:F q n ≤ ∑ m∈Finset.Icc 1 (K+1),F m n :=zb (f:=fun m=>F m n)
    (fun _ _=>Zc (fun _ _=>WG _))
    (X0.mpr ⟨eg,by omega⟩)
  have ef:F (q+1) n ≤ ∑ m∈Finset.Icc 1 (K+1),F m n :=zb (f:=fun m=>F m n)
    (fun _ _=>Zc (fun _ _=>WG _))
    (X0.mpr ⟨by omega,by omega⟩)
  dsimp only[G,F] at *;linarith
 exact yn hP eb
private lemma qdk {α : Type*} [MeasurableSpace α] {ν : ZV α} [XY ν] {S : α → α} (hS : zo S ν ν)
 {φ : α → ℝ} (hφ : zn φ ν) (ek : ∀ x, |φ x| ≤ 1)
 {R L p : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L) (hp : 1 ≤ p) :
 (∫ x, |((R : ℝ)⁻¹) * ∑ r ∈ range R, φ (S^[r] x)| ∂ν) ≤
  (∫ x, |((L : ℝ)⁻¹) * ∑ ℓ ∈ range L, φ (S^[ℓ * p] x)| ∂ν) + ((p * L : ℕ) : ℝ) / (R : ℝ) := by
 have eb: ∀ r:ℕ,zn (fun x=>φ (S^[r] x)) ν :=fun r=>(hS.iterate r).integrable_comp_of_integrable hφ
 set Q:ℕ:=R/(p*L);set M:ℕ:=Q*(p*L);have el:M≤R:=Nat.div_mul_le_self R (p*L);have eo:R-M<p*L:=by
  have h:=Yp R (p*L);have ew:=Vg R (Yv (by omega:0<p) (by omega:0<L))
  dsimp only[M,Q];rw[Nat.mul_comm] at h;omega
 have ee: ∀ x:ℝ → Prop,True:=fun _=>trivial
 clear ee
 have en: ∀ x : α,|((R:ℝ)⁻¹) * ∑ r∈range R,φ (S^[r] x)| ≤ ((R:ℝ)⁻¹) * |∑ r∈range M,φ (S^[r] x)| +
    ((p*L:ℕ):ℝ)/(R:ℝ):=by
  intro x;have ei:R=M+(R-M):=(Nat.add_sub_of_le el).symm
  conv_lhs=>rw[ei]
  rw[sum_range_add,mul_add];refine(abs_add_le _ _).trans ?_
  rw[←ei,WH,WH,zE (YS.mpr (zz R))];refine zu ?_ _
  rw[inv_mul_eq_div];refine Zn ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  calc
   ∑ i∈range (R-M),|φ (S^[M+i] x)| ≤ ∑ _i∈range (R-M),(1:ℝ) :=Zb (fun i _=>ek _)
   _ = ((R-M:ℕ):ℝ):=by simp
   _ ≤ ((p*L:ℕ):ℝ):=Zs.mpr (YT eo)
 have ed: ∀ x : α,∑ r∈range M,φ (S^[r] x) = ∑ m∈range Q,∑ b∈range p,
    ∑ ℓ ∈ range L,φ (S^[ℓ * p] (S^[m*(p*L)+b] x)):=by
  intro x
  have h1: ∀ q:ℕ,∑ r∈range (q*(p*L)),φ (S^[r] x) =
    ∑ m∈range q,∑ j∈range (p*L),φ (S^[m*(p*L)+j] x):=by
   intro q
   induction q with
   | zero=>simp
   | succ q ih =>
    rw[Nat.succ_mul,sum_range_add,ih,ZL]
  have h2: ∀(ec:ℕ),∑ j∈range (p*L),φ (S^[ec+j] x) =
    ∑ b∈range p,∑ ℓ ∈ range L,φ (S^[ℓ * p] (S^[ec+b] x)):=by
   intro ec
   have ej: ∀ k:ℕ,∑ j∈range (p*k),φ (S^[ec+j] x) =
     ∑ ℓ ∈ range k,∑ b∈range p,φ (S^[ℓ * p] (S^[ec+b] x)):=by
    intro k
    induction k with
    | zero=>simp
    | succ k ih =>
     rw[Nat.mul_succ,sum_range_add,ih,ZL];congr 1;refine Za rfl (fun b _=>?_)
     rw[←iterate_add_apply];congr 2;ring
   rw[ej L,sum_comm]
  rw[h1 Q];exact Za rfl (fun m _=>h2 (m*(p*L)))
 have ef:zn
  (fun x=>|((L:ℝ)⁻¹) * ∑ ℓ ∈ range L,φ (S^[ℓ * p] x)|) ν :=
  ((Y0 _ (fun ℓ _=>eb (ℓ * p))).const_mul _).norm
 have eg:(∫ x,((R:ℝ)⁻¹) * |∑ r∈range M,φ (S^[r] x)| ∂ν) ≤
  ∫ x,|((L:ℝ)⁻¹) * ∑ ℓ ∈ range L,φ (S^[ℓ * p] x)| ∂ν:=by
  let g : α → ℝ:=fun y=>|((L:ℝ)⁻¹) * ∑ ℓ ∈ range L,φ (S^[ℓ * p] y)|
  have es: ∀ x : α,|∑ r∈range M,φ (S^[r] x)| ≤
    (L:ℝ) * ∑ m∈range Q,∑ b∈range p,g (S^[m*(p*L)+b] x):=by
   intro x;rw[ed x,Finset.mul_sum];refine(abs_sum_le_sum_abs _ _).trans (Zb (fun m _=>?_))
   rw[Finset.mul_sum];refine(abs_sum_le_sum_abs _ _).trans (Zb (fun b _=>?_))
   dsimp only[g];have et:(0:ℝ)<(L:ℝ):=Nat.cast_pos.mpr (by omega)
   have h1 : |(L:ℝ)⁻¹ * ∑ ℓ ∈ range L,φ (S^[ℓ * p] (S^[m*p*L+b] x))| =
    (L:ℝ)⁻¹ * |∑ ℓ ∈ range L,φ (S^[ℓ * p] (S^[m*p*L+b] x))|:=by
    rw[WH,abs_of_pos (inv_pos.mpr et)]
   rw[show m*(p*L)=m*p*L by ring] at *
   rw[h1,←mul_assoc,mul_inv_cancel₀ et.ne',one_mul]
  have eh: ∀ s:ℕ,(∫ x,g (S^[s] x) ∂ν) = ∫ x,g x ∂ν :=fun s=>by
    have ev:XZ g (MeasureTheory.Measure.map (S^[s]) ν) :=by rw[(hS.iterate s).map_eq];exact ef.1
    have h1:=integral_map (hS.iterate s).measurable.aemeasurable ev
    rw[(hS.iterate s).map_eq] at h1;exact h1.symm
  have Y: ∀ s:ℕ,zn (fun x=>g (S^[s] x)) ν :=fun s=>(hS.iterate s).integrable_comp_of_integrable ef
  rw[Y2]
  calc
   ((R:ℝ)⁻¹)*(∫ x,|∑ r∈range M,φ (S^[r] x)| ∂ν)
     ≤ ((R:ℝ)⁻¹)*(∫ x,(L:ℝ) * ∑ m∈range Q,∑ b∈range p,g (S^[m*(p*L)+b] x) ∂ν):=by
      refine Zo (Zf (Y0 _ (fun r _=>eb r)).norm ((Y0 _ (fun m _ =>Y0 _ (fun b _ =>
         Y (m*(p*L)+b)))).const_mul _) es) (by positivity)
   _ = (((M:ℝ)/(R:ℝ)))*(∫ x,g x ∂ν):=by
    rw[MeasureTheory.integral_const_mul,Y1 _ (fun m _ =>Y0 _ (fun b _=>Y _))]
    simp only[MeasureTheory.integral_finsetSum _ (fun b _=>Y _),eh,sum_const,ZM,nsmul_eq_mul]
    dsimp only[M];push_cast;ring
   _ ≤ 1*(∫ x,g x ∂ν) :=Zp
     (div_le_one_of_le₀ (Zs.mpr el) (by positivity))
     (Ze (fun _=>WG _))
   _ = ∫ x,g x ∂ν:=one_mul _
 have eu:zn
  (fun x=>|((R:ℝ)⁻¹) * ∑ r∈range R,φ (S^[r] x)|) ν :=
  ((Y0 _ (fun r _=>eb r)).const_mul _).norm
 have er:zn
  (fun x=>((R:ℝ)⁻¹) * |∑ r∈range M,φ (S^[r] x)|) ν :=
  (Y0 _ (fun r _=>eb r)).norm.const_mul _
 calc
  (∫ x,|((R:ℝ)⁻¹) * ∑ r∈range R,φ (S^[r] x)| ∂ν)
    ≤ ∫ x,(((R:ℝ)⁻¹) * |∑ r∈range M,φ (S^[r] x)| + ((p*L:ℕ):ℝ)/(R:ℝ)) ∂ν :=Zf eu (er.add (Zl _)) en
  _ = (∫ x,((R:ℝ)⁻¹) * |∑ r∈range M,φ (S^[r] x)| ∂ν)+((p*L:ℕ):ℝ)/(R:ℝ):=by
   rw[MeasureTheory.integral_add er (MeasureTheory.integrable_const _),
    integral_const,probReal_univ,one_smul]
  _ ≤ _:=add_le_add_left eg _
private lemma qcD {P : zS} (hP : zA P) {s : ℕ → ℕ} (eu : ∀ ℓ : ℕ, 1 ≤ ℓ → y5 P (fun n => ℓ * s n))
 {B : Set ℝ} (hB : zi B) {ε : ℝ} (hε : 0 < ε) :
 ∃ L N : ℕ, 1 ≤ L ∧ ∀ n ≥ N,(∫ x, |((L : ℝ)⁻¹) * (∑ m ∈ range L,
    (((qf P)^[m * s n] ⁻¹' B).indicator (fun _ => (1 : ℝ)) x - (qa P).real B))| ∂(qa P)) < ε := by
 have :=qo hP;have Y:=yM hP;have ez:=qU hP;set L:ℕ:=max 1 (Nat.ceil (2 / ε^2)+1);have eJ:1≤L:=ZS _ _
 have eD:1/(L:ℝ) < ε^2/2:=by
  have hε2:0 < ε^2:=sq_pos_of_pos hε;have eL:2 / ε^2<(L:ℝ):=by
   have ha:Nat.ceil (2 / ε^2)+1≤L:=ZT _ _;have hb:2 / ε^2≤(Nat.ceil (2 / ε^2):ℝ):=YD _
   have hc:(Nat.ceil (2 / ε^2):ℝ)+1≤(L:ℝ):=by exact_mod_cast ha
   linarith
  rw[Wo (by positivity:(0:ℝ)<(L:ℝ))]
  have :=(Wo hε2).mp eL;linarith
 have ec: ∀(t:ℕ),(qa P).real (((qf P)^[t] ⁻¹' B)∩B)=(qa P).real (B∩(qd P)^[t] ⁻¹' B):=by
  intro t;have eg: ∀ x∈Set.Ico 0 (qq P),(qf P)^[t] ((qd P)^[t] x)=x:=by
   intro x hx
   induction t generalizing x with
   | zero=>rfl
   | succ t ih =>
    rw[Function.iterate_succ_apply' (qf P),iterate_succ_apply (qd P),
     ih (qd P x) (qas hP hx).1,ym hP hx]
  have eI:zi (((qf P)^[t] ⁻¹' B)∩B) :=((Y.iterate t).measurable hB).inter hB;simp only[Zg]
  rw[←(ez.iterate t).measure_preimage eI.nullMeasurableSet];unfold qa
  rw[MeasureTheory.Measure.smul_apply,MeasureTheory.Measure.smul_apply,ZY Xh,ZY Xh]
  rw[smul_eq_mul,smul_eq_mul]
  refine congrArg ENNReal.toReal (congrArg ((ENNReal.ofReal (qq P))⁻¹ * ·)
   (congrArg (fun S:Set ℝ=>volume S) ?_));ext x
  simp only[XR,z4];constructor
  · rintro⟨⟨hx1,hx2⟩,hxI⟩;rw[eg x hxI] at hx1;exact⟨⟨hx1,hx2⟩,hxI⟩
  · rintro⟨⟨hx1,hx2⟩,hxI⟩;rw[eg x hxI];exact⟨⟨hx1,hx2⟩,hxI⟩
 have ee: ∀(a b n:ℕ),(∫ x,(((qf P)^[a*s n] ⁻¹' B).indicator (fun _=>(1:ℝ)) x-(qa P).real B) *
   (((qf P)^[b*s n] ⁻¹' B).indicator (fun _=>(1:ℝ)) x-(qa P).real B) ∂(qa P)) =
  (qa P).real (B∩(qd P)^[(max a b-min a b)*s n] ⁻¹' B)-(qa P).real B*(qa P).real B:=by
  intro a b n
  let ψ : ℕ → ℝ → ℝ:=fun u x =>((qf P)^[u] ⁻¹' B).indicator (fun _=>(1:ℝ)) x-(qa P).real B
  have hψ_mul: ∀ u v,(∫ x,ψ u x * ψ v x ∂(qa P)) =
   (qa P).real (((qf P)^[u] ⁻¹' B)∩((qf P)^[v] ⁻¹' B))-(qa P).real B*(qa P).real B:=by
   intro u v;have hu:zi ((qf P)^[u] ⁻¹' B):=(Y.iterate u).measurable hB
   have hv:zi ((qf P)^[v] ⁻¹' B):=(Y.iterate v).measurable hB;set p:=(qa P).real B
   have el: ∀ x,ψ u x * ψ v x=(((qf P)^[u] ⁻¹' B)∩((qf P)^[v] ⁻¹' B)).indicator (fun _=>(1:ℝ)) x -
     p*((qf P)^[u] ⁻¹' B).indicator (fun _=>(1:ℝ)) x -
     p*((qf P)^[v] ⁻¹' B).indicator (fun _=>(1:ℝ)) x+p*p:=by
    intro x;dsimp only[ψ]
    by_cases ef:x∈(qf P)^[u] ⁻¹' B <;>
     by_cases eh:x∈(qf P)^[v] ⁻¹' B
    · have hi:x∈((qf P)^[u] ⁻¹' B)∩((qf P)^[v] ⁻¹' B):=⟨ef,eh⟩;rw[Z3 ef,Z3 eh,Z3 hi];ring
    · have hi:x∉((qf P)^[u] ⁻¹' B)∩((qf P)^[v] ⁻¹' B):=fun h=>eh h.2
      rw[Z3 ef,Z4 eh,Z4 hi];ring
    · have hi:x∉((qf P)^[u] ⁻¹' B)∩((qf P)^[v] ⁻¹' B):=fun h=>ef h.1
      rw[Z4 ef,Z3 eh,Z4 hi];ring
    · have hi:x∉((qf P)^[u] ⁻¹' B)∩((qf P)^[v] ⁻¹' B):=fun h=>ef h.1
      rw[Z4 ef,Z4 eh,Z4 hi];ring
   have es:zn (fun _:ℝ=>(1:ℝ)) (qa P) :=Zl (1:ℝ)
   have eo:=es.indicator (hu.inter hv);have ey:=(es.indicator hu).const_mul p
   have ex:=(es.indicator hv).const_mul p;have et:zn (fun _:ℝ=>p*p) (qa P) :=Zl (p*p)
   have ev:zn (fun x =>((qf P)^[u] ⁻¹' B∩(qf P)^[v] ⁻¹' B).indicator (fun _=>(1:ℝ)) x -
     p*((qf P)^[u] ⁻¹' B).indicator (fun _=>(1:ℝ)) x) (qa P) :=
    eo.sub ey
   have eM:zn (fun x =>(((qf P)^[u] ⁻¹' B∩(qf P)^[v] ⁻¹' B).indicator (fun _=>(1:ℝ)) x -
     p*((qf P)^[u] ⁻¹' B).indicator (fun _=>(1:ℝ)) x) -
     p*((qf P)^[v] ⁻¹' B).indicator (fun _=>(1:ℝ)) x) (qa P) :=
    ev.sub ex
   simp_rw[el]
   rw[MeasureTheory.integral_add eM et,MeasureTheory.integral_sub ev ex,z_ eo ey,Y2,
    Y2,Y3 _ (hu.inter hv),
    Y3 _ hu,Y3 _ hv,
    integral_const,probReal_univ]
   have eB:(qa P).real ((qf P)^[u] ⁻¹' B)=p:=by
    simp only[p,MeasureTheory.measureReal_def,(Y.iterate u).measure_preimage hB.nullMeasurableSet]
   have eG:(qa P).real ((qf P)^[v] ⁻¹' B)=p:=by
    simp only[p,MeasureTheory.measureReal_def,(Y.iterate v).measure_preimage hB.nullMeasurableSet]
   simp only[smul_eq_mul,mul_one,one_mul,eB,eG];ring
  rw[hψ_mul (a*s n) (b*s n)];congr 1;rcases le_total a b with ei | er
  · rw[max_eq_right ei,min_eq_left ei,Set.inter_comm];have hd:b*s n=a*s n+(b-a)*s n:=by
     rw[←Nat.add_mul,Nat.add_sub_of_le ei]
    rw[hd,Nat.add_comm,iterate_add,preimage_comp,←preimage_inter,Zg,
     (Y.iterate (a*s n)).measure_preimage
      (((Y.iterate _).measurable hB).inter hB).nullMeasurableSet,
     ← Zg,ec]
  · rw[max_eq_left er,min_eq_right er];have hd:a*s n=b*s n+(a-b)*s n:=by
     rw[←Nat.add_mul,Nat.add_sub_of_le er]
    rw[hd,Nat.add_comm,iterate_add,preimage_comp,←preimage_inter,Zg,
     (Y.iterate (b*s n)).measure_preimage
      (((Y.iterate _).measurable hB).inter hB).nullMeasurableSet,
     ← Zg,ec]
 have eC: ∀ᶠ n in atTop,∀ ℓ ∈ Finset.Icc 1 L,|(qa P).real (B∩(qd P)^[ℓ * s n] ⁻¹' B) -
   (qa P).real B*(qa P).real B| < ε^2/2 :=
  qbp (fun ℓ hℓ=>by
   have hm:=eu ℓ (X0.mp hℓ).1 B B hB hB;obtain⟨N,hN⟩:=zD.mp hm (ε^2/2) (by positivity)
   exact(ZU N).mono (fun n hn=>by simpa[Z5] using hN n hn))
 obtain⟨N,hN⟩:=zl.mp eC;refine⟨L,N,eJ,fun n hn=>?_⟩
 let g:ℝ → ℝ:=fun x =>((L:ℝ)⁻¹) * ∑ m∈range L,(((qf P)^[m*s n] ⁻¹' B).indicator (fun _=>(1:ℝ)) x -
    (qa P).real B)
 have eb:MemLp g 2 (qa P) :=(memLp_finsetSum (range L) (fun m _ =>((memLp_const (1:ℝ)).indicator
    ((Y.iterate (m*s n)).measurable hB)).sub
    (memLp_const _))).const_mul _
 have en:(∫ x,(g x)^2 ∂(qa P)) < ε^2:=by
  have el: ∀ x,(g x)^2=((L:ℝ)⁻¹)^2 * ∑ a∈range L,∑ b∈range L,
    (((qf P)^[a*s n] ⁻¹' B).indicator (fun _=>(1:ℝ)) x-(qa P).real B) *
    (((qf P)^[b*s n] ⁻¹' B).indicator (fun _=>(1:ℝ)) x-(qa P).real B):=by
   intro x;dsimp only[g];rw[mul_pow,sq (∑ _∈_,_),Finset.sum_mul]
   congr 1;exact Za rfl (fun a _=>Finset.mul_sum _ _ _)
  have ed: ∀ a b:ℕ,zn (fun x =>(((qf P)^[a*s n] ⁻¹' B).indicator (fun _=>(1:ℝ)) x-(qa P).real B) *
   (((qf P)^[b*s n] ⁻¹' B).indicator (fun _=>(1:ℝ)) x-(qa P).real B)) (qa P):=by
   intro a b
   have hm: ∀ k,MemLp
    (fun x=>((qf P)^[k*s n] ⁻¹' B).indicator (fun _=>(1:ℝ)) x-(qa P).real B) 2 (qa P):=fun k =>
    ((memLp_const (1:ℝ)).indicator ((Y.iterate _).measurable hB)).sub (memLp_const _)
   exact(hm a).integrable_mul (hm b)
  simp_rw[el];rw[MeasureTheory.integral_const_mul,Y1 _ (fun a _ =>Y0 _ (fun b _=>ed a b))]
  simp only[Y1 _ (fun b _=>ed _ b),ee]
  have ej: ∀ a∈range L,∀ b∈range L,(qa P).real (B∩(qd P)^[(max a b-min a b)*s n] ⁻¹' B) -
    (qa P).real B*(qa P).real B ≤
   if a=b then (1:ℝ) else ε^2/2:=by
   intro a ha b hb;have eN:=Z8.mp ha;have eO:=Z8.mp hb;by_cases ei:a=b
   · rw[if_pos ei]
     have h1:(qa P).real
      (B∩(qd P)^[(max a b-min a b)*s n] ⁻¹' B)≤1 :=
      qV
     have h2:0≤(qa P).real B*(qa P).real B:=by positivity
     linarith
   · rw[if_neg ei];set ℓ:=max a b-min a b;have hℓ : ℓ ∈ Finset.Icc 1 L:=X0.mpr ⟨by omega,by omega⟩
     exact YT ((abs_lt.mp (hN n hn ℓ hℓ)).2)
  have ek:(∑ a∈range L,∑ b∈range L,((qa P).real (B∩(qd P)^[(max a b-min a b)*s n] ⁻¹' B) -
    (qa P).real B*(qa P).real B)) ≤
   (L:ℝ)+((L:ℝ)^2)*(ε^2/2):=by
   calc
    _ ≤ ∑ a∈range L,∑ b∈range L,(if a=b then (1:ℝ) else ε^2/2) :=
     Zb (fun a ha=>Zb (fun b hb=>ej a ha b hb))
    _ ≤ ∑ a∈range L,((1:ℝ)+(L:ℝ)*(ε^2/2)):=by
     refine Zb (fun a ha=>?_)
     have eF: ∀ b∈range L,(if a=b then (1:ℝ) else ε^2/2)≤(if a=b then (1:ℝ) else 0) + ε^2/2:=by
      intro b _;split_ifs <;> linarith [show 0 < ε^2/2 by positivity]
     calc
      ∑ b∈range L,(if a=b then (1:ℝ) else ε^2/2)
        ≤ ∑ b∈range L,((if a=b then (1:ℝ) else 0) + ε^2/2) :=Zb eF
      _ = 1+(L:ℝ)*(ε^2/2):=by
       rw[Finset.sum_add_distrib,sum_ite_eq,if_pos ha,sum_const,ZM,nsmul_eq_mul]
    _ = (L:ℝ)+((L:ℝ)^2)*(ε^2/2):=by rw[sum_const,ZM,nsmul_eq_mul];ring
  have eP:(0:ℝ)<(L:ℝ):=Nat.cast_pos.mpr (by omega)
  calc
   ((L:ℝ)⁻¹)^2*(∑ a∈range L,∑ b∈range L,_)
     ≤ ((L:ℝ)⁻¹)^2*((L:ℝ)+(L:ℝ)^2*(ε^2/2)) :=Zo ek (by positivity)
   _ = 1/(L:ℝ) + ε^2/2:=by field_simp
   _ < ε^2/2 + ε^2/2:=by linarith
   _ = ε^2:=add_halves _
 have eH:(∫ x,|g x| ∂(qa P))^2 ≤ ∫ x,(g x)^2 ∂(qa P):=by
  have h1:=eLpNorm_le_eLpNorm_of_exponent_le (μ:=qa P) (f:=g) (p:=1) (q:=2) (by norm_num)
  have ew:=toReal_mono eb.ne h1;have eE:(eLpNorm g 1 (qa P)).toReal = ∫ x,|g x| ∂(qa P):=by
   have :=integral_norm_eq_lintegral_enorm eb.aestronglyMeasurable;simp only[norm_eq_abs] at this
   rw[this,eLpNorm_one_eq_lintegral_enorm eb.aestronglyMeasurable]
  have eA:(eLpNorm g 2 (qa P)).toReal^2 = ∫ x,(g x)^2 ∂(qa P):=by
   have h2:=MemLp.eLpNorm_eq_integral_rpow_norm
    (by norm_num:(2:ENNReal)≠0) (by norm_num:(2:ENNReal) ≠ ⊤) eb
   rw[h2,zh (by positivity)]
   simp only[toReal_ofNat,norm_eq_abs]
   rw[←Real.rpow_natCast _ 2,←rpow_mul (MeasureTheory.integral_nonneg (fun x=>by positivity))]
   norm_num
  rw[eE] at ew
  calc
   (∫ x,|g x| ∂(qa P))^2≤(eLpNorm g 2 (qa P)).toReal^2 :=pow_le_pow_left₀ (Ze (fun _=>WG _)) ew 2
   _ = ∫ x,(g x)^2 ∂(qa P):=eA
 have eK:0 ≤ ∫ x,|g x| ∂(qa P) :=Ze (fun _=>WG _)
 nlinarith only[eK,hε,eH,en]
private lemma qaz {P : zS} (hP : zA P) {k : ℕ} (hk : 1 ≤ k) :
 ∃ m : ℕ, blockLen P m ≤ k ∧ k < blockLen P (m + 1) := by
 have eb:=qp P hP.m_le (Ya hP) (Yb hP)
 have ec:∃ M:ℕ,k<blockLen P M:=⟨k+1,ZQ (ze k) (eb.id_le (k+1))⟩
 classical
 set M:=Nat.find ec;have ee:k<blockLen P M:=YF ec;have Y:0<M:=by
  by_contra h0;push Not at h0;have :M=0:=by omega
  rw[this,yi] at ee;omega
 refine⟨M-1,?_,by rwa[Z0 Y]⟩
 by_contra ed;push Not at ed;exact YG ec (Nat.sub_lt Y zero_lt_one) ed
private lemma qcL {P : zS} (hP : zA P) {k R : ℕ → ℕ} (ej : Tendsto k atTop atTop)
 (ev : ∀ᶠ n in atTop, 1 ≤ R n)
 {C : ℝ} (_hC : 0 < C) (e3 : ∀ᶠ n in atTop, (k n : ℝ) ≤ C * (R n : ℝ))
 {B : Set ℝ} (hB : zi B) :
 Tendsto
  (fun n : ℕ =>∫ x, |((R n : ℝ)⁻¹) * (∑ j ∈ range (R n),
     (((qf P)^[j * k n] ⁻¹' B).indicator (fun _ => (1 : ℝ)) x - (qa P).real B))| ∂(qa P))
  atTop (nhds 0) := by
 have :=qo hP;have eR:=yM hP;have eU: ∀ᶠ n in atTop,1≤k n:=ej.eventually (ZU 1)
 let Y:ℕ → ℕ:=fun n =>if h:1≤k n then Classical.choose (qaz hP h) else 0
 have ed: ∀ᶠ n in atTop,blockLen P (Y n)≤k n∧k n<blockLen P (Y n+1) :=eU.mono (fun n hn=>by
   dsimp only[Y];rw[dif_pos hn]
   exact zk (qaz hP hn))
 have ec:Tendsto Y atTop atTop:=by
  rw[Xo];intro M;obtain⟨eF,eL⟩:=zl.mp ed;obtain⟨eG,eu⟩:=(Xo.mp ej) (blockLen P M)
  refine⟨max eF eG,fun n hn=>?_⟩
  have h1:=(eL n (ZP (ZS _ _) hn)).2;have h2:=eu n (ZP (ZT _ _) hn);by_contra eC;push Not at eC
  have ul:blockLen P (Y n+1)≤blockLen P M :=(qp P hP.m_le (Ya hP) (Yb hP)).monotone eC;omega
 let eb:ℕ → ℕ:=fun n =>if k n=0 then 1 else (qc P (Y n+1)+k n-1)/k n
 have ee: ∀ᶠ n in atTop,1≤eb n∧qc P (Y n+1)≤eb n*k n∧eb n*k n<2*qc P (Y n+1) :=
  (eU.and ed).mono (fun n ⟨hkn1,_,hkhi⟩=>by
   have ue:k n≠0:=by omega
   have eZ:k n<qc P (Y n+1):=by unfold qc;omega
   set E:=qc P (Y n+1);have eM:eb n=(E+k n-1)/k n:=if_neg ue;rw[eM];set p:=(E+k n-1)/k n
   have uh:k n*p+(E+k n-1) % k n=E+k n-1:=Yp _ _;have ug:=Vg (E+k n-1) (by omega:0<k n)
   have eK:E≤p*k n:=by rw[Nat.mul_comm];omega
   have eT:p*k n<2*E:=by rw[Nat.mul_comm];omega
   have eO:1≤p:=by
    rcases Nat.eq_zero_or_pos p with e7 | uc
    · rw[e7,zero_mul] at eK;omega
    · exact uc
   exact⟨eO,eK,eT⟩)
 have ew: ∀ ℓ : ℕ,1 ≤ ℓ → y5 P (fun n=>ℓ * (eb n*k n)):=by
  intro ℓ hℓ A D hA hD;by_contra eE;rw[zD] at eE;push Not at eE;obtain⟨δ,hδ,ei⟩:=eE
  obtain⟨eH,eP⟩:=zl.mp ee
  have en: ∀ i:ℕ,∃ n:ℕ,max eH i≤n ∧ δ ≤ dist ((qa P).real (A∩(qd P)^[ℓ * (eb n*k n)] ⁻¹' D))
    ((qa P).real A*(qa P).real D) :=
   fun i=>ei (max eH i)
  let sub:ℕ → ℕ:=fun i =>Nat.rec (Classical.choose (en 0))
    (fun _ prev=>Classical.choose (ei (max (prev+1) (Classical.choose ((Xo.mp ec) (Y prev+1)))))) i
  have eD: ∀ i,eH≤sub i:=by
   intro i
   induction i with
   | zero=>exact ZP (ZS _ _) (zk (en 0)).1
   | succ i ih =>
    let K:=max (sub i+1) (Classical.choose ((Xo.mp ec) (Y (sub i)+1)))
    have h:K≤sub (i+1):=(zk (ei K)).1;exact ZP ih (ZP (Yu _) (ZP (ZS _ _) h))
  have eA: ∀ i,δ ≤ dist ((qa P).real (A∩(qd P)^[ℓ * (eb (sub i)*k (sub i))] ⁻¹' D))
   ((qa P).real A*(qa P).real D):=by
   intro i
   cases i with
   | zero=>exact(zk (en 0)).2
   | succ i=>exact(zk (ei (max (sub i+1) _))).2
  have eg:StrictMono (fun i=>Y (sub i)+1):=by
   refine Zq (fun i=>Ys ?_)
   set M:=Classical.choose ((Xo.mp ec) (Y (sub i)+1));have hM:=zk ((Xo.mp ec) (Y (sub i)+1))
   have eK:M≤sub (i+1) :=ZP (ZT _ _) (zk (ei (max (sub i+1) M))).1;exact hM (sub (i+1)) eK
  classical
  let ef:ℕ → ℕ:=fun m =>if h:∃ i,Y (sub i)+1=m then
    let i:=Nat.find h
    ℓ * (eb (sub i)*k (sub i))
   else qc P m
  have eB: ∀ m:ℕ,qc P m≤ef m∧ef m<(2 * ℓ + 1)*qc P m:=by
   intro m;dsimp only[ef];split_ifs with ey
   · set i:=Nat.find ey;have hi:Y (sub i)+1=m:=YF ey;obtain⟨_,eW,eX⟩:=eP (sub i) (eD i)
     rw[hi] at eW eX;refine⟨ZP eW (Nat.le_mul_of_pos_left _ (by omega)),?_⟩
     calc
      ℓ * (eb (sub i)*k (sub i)) < ℓ * (2*qc P m):=(Nat.mul_lt_mul_left (by omega)).mpr eX
      _ ≤ (2 * ℓ + 1)*qc P m:=by rw[←Nat.mul_assoc,Nat.mul_comm ℓ 2];exact Z2 _ (by omega)
   · have eV:0<qc P m :=Yw (qi P hP.m_le (Ya hP) (Yb hP) m) _
     exact⟨le_rfl,by
      have :1*qc P m<(2 * ℓ + 1)*qc P m :=(Nat.mul_lt_mul_right eV).mpr (by omega)
      simpa using this⟩
  have el:=qaW hP (2 * ℓ) (by omega) (zm eB) A D hA hD
  have eN:=el.comp eg.tendsto_atTop;have er: ∀ i,ef (Y (sub i)+1) = ℓ * (eb (sub i)*k (sub i)):=by
   intro i;have ey:∃ j,Y (sub j)+1=Y (sub i)+1:=⟨i,rfl⟩;dsimp only[ef];rw[dif_pos ey]
   have e9:Nat.find ey=i:=eg.injective (YF ey);rw[e9]
  obtain⟨I,hI⟩:=(zD.mp eN) (δ / 2) (YV hδ);have eC:=hI I le_rfl;dsimp only[Function.comp_def] at eC
  rw[er I] at eC;linarith [eA I]
 have ez:Tendsto (fun n=>(eb n:ℝ)/(R n:ℝ))
  atTop (nhds 0):=by
  have ex:Tendsto
   (fun m=>((P.r m+1:ℕ):ℝ)/(blockLen P m:ℝ)) atTop (nhds 0):=by
   have h1:Tendsto (fun m=>(P.r m:ℝ)/(blockLen P m:ℝ))
    atTop (nhds 0) :=
    YW (fun _=>by positivity) (fun m =>Zn (by
      have :(1:ℝ)≤(P.r m:ℝ):=by exact_mod_cast (show 1≤P.r m by have :=(Ya hP) m;omega)
      nlinarith only[this]) (zz _)) (Yd hP)
   have h2:=h1.add (yR hP).tendsto_atTop_zero;convert h2 using 1
   · ext m;push_cast;ring
   · simp
  have eo: ∀ᶠ m in atTop,(qc P (m+1):ℝ)≤4*((P.r m+1:ℕ):ℝ)*(blockLen P m:ℝ):=by
   have hc:=(yc hP).eventually (X9 (by norm_num:(0:ℝ)<1/2))
   have uf:=((yc hP).comp (Xs 1)).eventually (X9 (by norm_num:(0:ℝ)<1/2))
   have ud:=(Yd hP).eventually (X9 (by norm_num:(0:ℝ)<1/2))
   refine(hc.and (uf.and ud)).mono (fun m ⟨hcm,hcm1,hrm2⟩=>?_)
   have et:(0:ℝ)<(blockLen P m:ℝ) :=Nat.cast_pos.mpr (qi P hP.m_le (Ya hP) (Yb hP) m)
   have eY:(0:ℝ)<(blockLen P (m+1):ℝ) :=Nat.cast_pos.mpr (qi P hP.m_le (Ya hP) (Yb hP) (m+1))
   have e0:(elevOffset P m:ℝ)≤(blockLen P m:ℝ)/2:=by have :=(Wo et).mp hcm;linarith
   have ui:(elevOffset P (m+1):ℝ)≤(blockLen P (m+1):ℝ)/2:=by have :=(Wo eY).mp hcm1;linarith
   have ub:(P.r m:ℝ)^2≤(blockLen P m:ℝ)/2:=by have :=(Wo et).mp hrm2;linarith
   have uj:(blockLen P (m+1):ℝ)≤2*((P.r m+1:ℕ):ℝ)*(blockLen P m:ℝ):=by
    have hs:=q9 P hP.m_le (Ya hP) (Yb hP) m;have hd:((P.r m*(P.r m-1)/2:ℕ):ℝ)≤(P.r m:ℝ)^2:=by
     have :P.r m*(P.r m-1)/2≤P.r m*P.r m :=(Zw _ _).trans (Z1 _ (Yt _ _));rw[sq];exact_mod_cast this
    have e8:(blockLen P (m+1):ℝ)=((P.r m+1:ℕ):ℝ)*(blockLen P m:ℝ)+(P.r m:ℝ)*(elevOffset P m:ℝ) +
      ((P.r m*(P.r m-1)/2:ℕ):ℝ):=by exact_mod_cast hs
    rw[e8];push_cast;nlinarith only[e0,ub,hd,et,show (0:ℝ)≤(P.r m:ℝ) from zz _]
   have eS:(qc P (m+1):ℝ)=(blockLen P (m+1):ℝ)+(elevOffset P (m+1):ℝ):=by
    unfold qc;exact_mod_cast rfl
   rw[eS];linarith
  refine WS (zm (fun _=>by positivity))
   ((ev.and (e3.and (ed.and (ee.and (ec.eventually eo))))).mono
    (fun n ⟨hRn,hkRn,⟨hmlo,_⟩,⟨_,_,hmhi⟩,hehr⟩=>?_))
   (g:=fun n=>(8*C)*(((P.r (Y n)+1:ℕ):ℝ)/(blockLen P (Y n):ℝ)))
   (by simpa using (ex.comp ec).const_mul (8*C))
  have ua:(0:ℝ)<(R n:ℝ):=Nat.cast_pos.mpr (by omega)
  have et:(0:ℝ)<(blockLen P (Y n):ℝ) :=Nat.cast_pos.mpr (qi P hP.m_le (Ya hP) (Yb hP) (Y n))
  have eI:(0:ℝ)<(k n:ℝ):=ZQ et (Zs.mpr hmlo);have uk:(eb n:ℝ)*(k n:ℝ)≤2*(qc P (Y n+1):ℝ):=by
   exact_mod_cast YT hmhi
  calc
   (eb n:ℝ)/(R n:ℝ)=((eb n:ℝ)*(k n:ℝ))/((R n:ℝ)*(k n:ℝ)) :=(mul_div_mul_right _ _ eI.ne').symm
   _ ≤ (8*((P.r (Y n)+1:ℕ):ℝ)*(blockLen P (Y n):ℝ))/((R n:ℝ)*(k n:ℝ)) :=
    Zn (by linarith) (by positivity)
   _ = 8*((P.r (Y n)+1:ℕ):ℝ)*((blockLen P (Y n):ℝ)/((R n:ℝ)*(k n:ℝ))):=by ring
   _ ≤ 8*((P.r (Y n)+1:ℕ):ℝ)*(C/(blockLen P (Y n):ℝ)):=by
    refine Zo ?_ (by positivity)
    rw[zp (WM ua eI) et];have h1:(k n:ℝ)*(k n:ℝ)≤C*(R n:ℝ)*(k n:ℝ) :=Zp hkRn eI.le
    have h2:(blockLen P (Y n):ℝ)*(blockLen P (Y n):ℝ)≤(k n:ℝ)*(k n:ℝ) :=
     mul_le_mul (Zs.mpr hmlo) (Zs.mpr hmlo) et.le eI.le
    linarith
   _ = (8*C)*(((P.r (Y n)+1:ℕ):ℝ)/(blockLen P (Y n):ℝ)):=by ring
 rw[zD];intro ε hε;obtain⟨L,eF,e4,eQ⟩:=qcD hP ew hB (YV hε)
 have eJ: ∀ᶠ n in atTop,((eb n*L:ℕ):ℝ)/(R n:ℝ) < ε / 2:=by
  have ht:Tendsto (fun n=>((eb n*L:ℕ):ℝ)/(R n:ℝ))
   atTop (nhds 0):=by
   have :=ez.const_mul (L:ℝ);convert this using 1
   · ext n;push_cast;ring
   · simp
  exact ht.eventually (X9 (YV hε))
 obtain⟨eG,eu⟩:=zl.mp (ev.and (ee.and eJ));refine⟨max eF eG,fun n hn=>?_⟩
 obtain⟨hRn,⟨eO,_,_⟩,hpLlt⟩:=eu n (ZP (ZT _ _) hn)
 rw[Real.dist_eq,sub_zero,abs_of_nonneg (Ze (fun _=>WG _))]
 let φ : ℝ → ℝ:=fun x=>B.indicator (fun _=>(1:ℝ)) x-(qa P).real B
 have hφ_int:zn φ (qa P) :=((Zl (1:ℝ)).indicator hB).sub (Zl _);have hφ_bd: ∀ x,|φ x| ≤ 1:=by
  intro x;dsimp only[φ];have h0:0≤(qa P).real B:=Zh;have h1:(qa P).real B≤1:=qV;by_cases hx:x∈B
  · rw[Z3 hx,abs_le];constructor <;> linarith
  · rw[Z4 hx,abs_le];constructor <;> linarith
 have eh:=qdk (eR.iterate (k n)) hφ_int hφ_bd hRn e4 eO
 have es: ∀ r:ℕ,∀ x,φ (((qf P)^[k n])^[r] x)=((qf P)^[r*k n] ⁻¹' B).indicator (fun _=>(1:ℝ)) x -
   (qa P).real B:=by
  intro r x;dsimp only[φ];rw[←XD,Nat.mul_comm];rfl
 have ek: ∀ ℓ : ℕ,∀ x,φ (((qf P)^[k n])^[ℓ * eb n] x) =
  ((qf P)^[ℓ * (eb n*k n)] ⁻¹' B).indicator (fun _=>(1:ℝ)) x-(qa P).real B:=by
  intro ℓ x;dsimp only[φ];rw[←XD,show k n*(ℓ * eb n) = ℓ * (eb n*k n) from by ring]
  rfl
 simp_rw[ek] at eh;simp_rw[es] at eh;linarith [eh,eQ n (ZP (ZS _ _) hn),hpLlt]
private lemma qaR {P : zS} (hP : zA P) {k : ℕ → ℕ} (en : Tendsto k atTop atTop)
 (eA : ∀ᶠ n in atTop, k n ≤ P.r n + 2) :
 q7 P (fun n => k n * qc P n) := by
 have :=qo hP;have ul:=qU hP;intro N B hB;have eQ:=yL hB;rw[zD];intro ε hε;set η : ℝ:=ε / 8
 have hη : 0 < η:=by positivity
 let Y:ℕ → ℕ:=fun n=>P.r n-k n
 let ej:ℕ → ℕ:=fun n =>if (η * ((P.r n+1:ℕ):ℝ)≤(Y n:ℝ))∧1≤Y n then Y n else k n+1
 have er: ∀ᶠ n in atTop,1≤ej n :=zm (fun n=>by
   dsimp only[ej];split_ifs with h
   · exact h.2
   · omega)
 have ez: ∀ᶠ n in atTop,(k n:ℝ)≤max 1 (2 / η)*(ej n:ℝ) :=eA.mono (fun n og=>by
   dsimp only[ej];split_ifs with h
   · have eT:(k n:ℝ)≤2*((P.r n+1:ℕ):ℝ):=by exact_mod_cast (show k n≤2*(P.r n+1) by omega)
     have u8:((P.r n+1:ℕ):ℝ)≤(Y n:ℝ) / η :=(zG hη).mpr (by linarith [h.1])
     calc
      (k n:ℝ)≤(2 / η)*(Y n:ℝ):=by
       have :(2 / η)*(Y n:ℝ)=2*((Y n:ℝ) / η):=by ring
       linarith
      _ ≤ max 1 (2 / η)*(Y n:ℝ) :=Zp (ZT _ _) (zz _)
   · calc (k n:ℝ)≤1*((k n+1:ℕ):ℝ):=by push_cast;linarith
      _ ≤ max 1 (2 / η)*((k n+1:ℕ):ℝ) :=Zp (ZS _ _) (zz _))
 have uY:=(qcL hP en er (ZQ zero_lt_one (ZS _ _)) ez eQ).eventually
  (X9 (show (0:ℝ) < ε / 4 by positivity))
 have eL: ∀ᶠ n in atTop,((P.r n:ℝ)^2)/(blockLen P n:ℝ)<min (1/2) (ε / 24) :=
  (Yd hP).eventually (X9 (by positivity))
 have uc: ∀ᶠ n in atTop,4/((P.r n+1:ℕ):ℝ) < ε / 8:=by
  have ht:Tendsto (fun n=>4/((P.r n+1:ℕ):ℝ)) atTop (nhds 0) :=tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.comp (y4 (Ye hP)))
  exact ht.eventually (X9 (by positivity))
 have eK: ∀ᶠ n in atTop,(∑ y∈range (blockLen P (n+1)),
   |(qa P).real (qb P (n+1) y∩(qd P)^[blockLen P (n+1)] ⁻¹' B) -
    (qa P).real (qb P (n+1) y)*(qa P).real B|) < ε / 4:=by
  have h0:=(qbr hP N B hB).comp (Xs 1);exact(h0.eventually (X9 (by positivity)))
 have eU: ∀ᶠ n in atTop,1≤k n:=en.eventually (ZU 1);have ua: ∀ᶠ n in atTop,N≤n:=ZU N
 have uu:=ua.and (eU.and (eA.and (uY.and (eL.and (uc.and eK)))));obtain⟨uy,ug⟩:=zl.mp uu
 refine⟨uy,fun n hn=>?_⟩
 obtain⟨uK,od,u9,ui,eX,uG,uq⟩:=ug n hn;have oe:=(Ya hP) n
 have ey:0<blockLen P n:=qi P hP.m_le (Ya hP) (Yb hP) n
 have eI:(0:ℝ)<(blockLen P n:ℝ):=Nat.cast_pos.mpr ey;have eo:(0:ℝ)<((P.r n+1:ℕ):ℝ):=by positivity
 have ew:P.r n*P.r n<blockLen P n:=by
  have h1:((P.r n:ℝ)^2)/(blockLen P n:ℝ)<1 :=lt_trans eX (ZR (min_le_left _ _) (by norm_num))
  have h2:(P.r n:ℝ)*(P.r n:ℝ)<(blockLen P n:ℝ):=by have :=(div_lt_one eI).mp h1;simpa[sq] using this
  exact_mod_cast h2
 rw[Z5,sub_zero,zE (Zc (fun _ _=>WG _))]
 set E:Set ℝ:=(qd P)^[k n*qc P n] ⁻¹' B;have uQ:zi E:=(ul.iterate _).measurable eQ
 let c:ℕ → ℕ → ℝ:=fun a j =>(qa P).real (ql P n a j∩E)-(qa P).real (ql P n a j)*(qa P).real B
 have eB: ∀ a<blockLen P n,∀ j≤P.r n,|c a j| ≤ (qa P).real (qb P n a)/((P.r n+1:ℕ):ℝ):=by
  intro a ha j hj;have hb:qh P n j+a<blockLen P (n+1):=by
   have :=qX P hP.m_le (Ya hP) (Yb hP) n;have :=(qn P hP.m_le (Ya hP) (Yb hP) n).monotone hj;omega
  have h1:=qaG hP (n+1) (qh P n j+a) (k n*qc P n) B;rw[←q0 hP n ha hj];exact h1
 have el:(∑ a∈range (blockLen P n),(qa P).real (qb P n a))≤1:=by
  have e7:=qz P hP.m_le (Ya hP) (Yb hP) n;rw[←measureReal_biUnion_finset e7.2 (fun a _=>qA P n a)]
  exact qV
 let eg:Finset ℕ:=range (Y n)
 let eb:Finset ℕ:=(range (P.r n+1)).filter (fun j=>Y n≤j∧(j+k n<P.r n+2∨P.r n-1≤j))
 let ec:Finset ℕ:=(range (P.r n+1)).filter (fun j=>P.r n+2≤j+k n∧j+2≤P.r n)
 have eC:Disjoint eb ec:=X2.mpr (fun j uN uV=>by simp only[eb,ec,ZJ] at uN uV;omega)
 have eP:Disjoint eg (eb∪ec):=X2.mpr (fun j uM ux=>by
  simp only[eg,eb,ec,Y,Finset.mem_union,Z8,ZJ] at uM ux
  omega)
 have eS:range (P.r n+1)=eg∪(eb∪ec):=by ext j;simp only[eg,eb,ec,Y,Finset.mem_union,Z8,ZJ];omega
 have uD:(∑ a∈range (blockLen P n),|(qa P).real (qb P n a∩E) -
   (qa P).real (qb P n a)*(qa P).real B|) ≤
  (∑ a∈range (blockLen P n),|∑ j∈eg,c a j|) +
  (∑ a∈range (blockLen P n),∑ j∈eb,|c a j|) +
  (∑ a∈range (blockLen P n),∑ j∈ec,|c a j|):=by
  rw[←z8,←z8];refine Zb (fun a ha=>?_)
  have et:(qa P).real E=(qa P).real B:=by
   simp only[E,MeasureTheory.measureReal_def,(ul.iterate _).measure_preimage eQ.nullMeasurableSet]
  rw[←et,qbN hP n (Z8.mp ha) uQ,et];change |∑ j∈range (P.r n+1),c a j| ≤ _;rw[eS,X8 eP,X8 eC]
  have h1:=abs_add_le (∑ j∈eg,c a j) ((∑ j∈eb,c a j)+(∑ j∈ec,c a j))
  have h2:=abs_add_le (∑ j∈eb,c a j) (∑ j∈ec,c a j);have h3:=abs_sum_le_sum_abs (fun j=>c a j) eb
  have h4:=abs_sum_le_sum_abs (fun j=>c a j) ec
  linarith
 have uA:(∑ a∈range (blockLen P n),|∑ j∈eg,c a j|) < ε / 2:=by
  by_cases es : η * ((P.r n+1:ℕ):ℝ)≤(Y n:ℝ)∧1≤Y n
  · have ex:ej n=Y n:=if_pos es;have uL:Y n+k n≤P.r n+1:=by dsimp only[Y] at es ⊢;omega
    have u7:=qaI hP uK hB (k n) (Y n) uL
    have uH:((k n*P.r n+k n*(k n-1)/2:ℕ):ℝ)/(blockLen P n:ℝ) < ε / 4:=by
     have uj:k n*P.r n+k n*(k n-1)/2≤6*(P.r n*P.r n):=by
      have h1:k n≤2*P.r n:=by omega
      have h2:k n*P.r n≤2*(P.r n*P.r n):=by nlinarith only[h1]
      have h3:k n*(k n-1)/2≤k n*k n :=(Zw _ _).trans (Z1 _ (Yt _ _))
      have h4:k n*k n≤4*(P.r n*P.r n):=by nlinarith only[h1]
      omega
     have eM:((k n*P.r n+k n*(k n-1)/2:ℕ):ℝ)≤6*((P.r n:ℝ)^2):=by rw[sq];exact_mod_cast uj
     have uF:((P.r n:ℝ)^2)/(blockLen P n:ℝ) < ε / 24 :=ZQ eX (min_le_right _ _)
     calc
      ((k n*P.r n+k n*(k n-1)/2:ℕ):ℝ)/(blockLen P n:ℝ)
        ≤ (6*((P.r n:ℝ)^2))/(blockLen P n:ℝ) :=Zn eM eI.le
      _ = 6*(((P.r n:ℝ)^2)/(blockLen P n:ℝ)):=by ring
      _ < ε / 4:=by linarith
    have uP:(∫ y,|(((P.r n+1:ℕ):ℝ)⁻¹)*(∑ j∈range (Y n),
      (((qf P)^[j*k n] ⁻¹' B).indicator (fun _=>(1:ℝ)) y-(qa P).real B))| ∂(qa P)) < ε / 4:=by
     have ek:(0:ℝ)<(Y n:ℝ):=Nat.cast_pos.mpr (by omega)
     have eN:(Y n:ℝ)≤((P.r n+1:ℕ):ℝ):=by exact_mod_cast (show Y n≤P.r n+1 by omega)
     have e9:(∫ y,|((Y n:ℝ)⁻¹)*(∑ j∈range (Y n),
       (((qf P)^[j*k n] ⁻¹' B).indicator (fun _=>(1:ℝ)) y-(qa P).real B))| ∂(qa P)) < ε / 4:=by
      simpa only[ex] using ui
     refine ZR ?_ e9
     have un:=yM hP
     have ei:zn (fun y:ℝ =>∑ j∈range (Y n),(((qf P)^[j*k n] ⁻¹' B).indicator (fun _=>(1:ℝ)) y -
        (qa P).real B)) (qa P) :=
      Y0 _ (fun j _ =>((Zl (1:ℝ)).indicator ((un.iterate _).measurable eQ)).sub (Zl _))
     refine Zf (ei.const_mul _).abs (ei.const_mul _).abs (fun y=>?_)
     rw[abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr eo.le),zE (YS.mpr ek.le)]
     exact Zp (inv_anti₀ ek eN) (WG _)
    linarith
  · have uk:(Y n:ℝ) < η * ((P.r n+1:ℕ):ℝ):=by
     by_cases h1:1≤Y n
     · exact lt_of_not_ge (fun uw=>es ⟨uw,h1⟩)
     · have h0:Y n=0:=by omega
       rw[h0,Nat.cast_zero];positivity
    have eT:(∑ a∈range (blockLen P n),|∑ j∈eg,c a j|)≤((Y n:ℝ)/((P.r n+1:ℕ):ℝ)) *
      ∑ a∈range (blockLen P n),(qa P).real (qb P n a):=by
     rw[Finset.mul_sum];refine Zb (fun a ha=>?_)
     have eH:=Z8.mp ha;refine(abs_sum_le_sum_abs _ _).trans ?_
     refine(Zb (fun j hj=>eB a eH j ?_)).trans ?_
     · have :=Z8.mp hj;dsimp only[Y] at this;omega
     · simp only[eg,sum_const,ZM,nsmul_eq_mul];ring_nf;rfl
    have eJ:(Y n:ℝ)/((P.r n+1:ℕ):ℝ) ≤ η :=((Wo eo).mpr uk).le
    have :(∑ a∈range (blockLen P n),|∑ j∈eg,c a j|) ≤ η :=
     eT.trans ((mul_le_of_le_one_right (by positivity) el).trans eJ)
    linarith [show η = ε / 8 from rfl]
 have uz:(∑ a∈range (blockLen P n),∑ j∈eb,|c a j|) < ε / 8:=by
  have uf:eb.card≤4:=by
   let eW:Finset ℕ:={Y n,Y n+1,P.r n-1,P.r n};have um:eb⊆eW:=fun j hj=>by
    simp only[eb,eW,Y,Finset.mem_filter,Finset.mem_range,Finset.mem_insert,z6] at hj ⊢;omega
   refine(Zd um).trans ?_
   exact(card_insert_le _ _).trans (Ym ((card_insert_le _ _).trans (Ym
     ((card_insert_le _ _).trans (by simp)) _)) _)
  have eT:(∑ a∈range (blockLen P n),∑ j∈eb,|c a j|)≤4/((P.r n+1:ℕ):ℝ):=by
   calc
    (∑ a∈range (blockLen P n),∑ j∈eb,|c a j|)
      ≤ ∑ a∈range (blockLen P n),((eb.card:ℝ)/((P.r n+1:ℕ):ℝ))*(qa P).real (qb P n a):=by
       refine Zb (fun a ha=>?_)
       have eH:=Z8.mp ha;refine(Zb (fun j hj=>eB a eH j ?_)).trans ?_
       · have :=(ZJ.mp hj).1;simp only[Z8] at this;omega
       · simp only[sum_const,nsmul_eq_mul];ring_nf;rfl
    _ = ((eb.card:ℝ)/((P.r n+1:ℕ):ℝ)) * ∑ a∈range (blockLen P n),(qa P).real (qb P n a):=by
     rw[←Finset.mul_sum]
    _ ≤ (eb.card:ℝ)/((P.r n+1:ℕ):ℝ) :=mul_le_of_le_one_right (by positivity) el
    _ ≤ 4/((P.r n+1:ℕ):ℝ) :=Zn (by exact_mod_cast uf) eo.le
  exact ZR eT uG
 have uE:(∑ a∈range (blockLen P n),∑ j∈ec,|c a j|) < ε / 4:=by
  let ef:ℕ × ℕ → ℕ:=fun p =>qh P n p.2+p.1+k n*qc P n-blockLen P (n+1)
  let g1:ℕ → ℝ:=fun y =>|(qa P).real (qb P (n+1) y∩(qd P)^[blockLen P (n+1)] ⁻¹' B) -
    (qa P).real (qb P (n+1) y)*(qa P).real B|
  have ut:=qX P hP.m_le (Ya hP) (Yb hP) n
  have eh: ∀ a<blockLen P n,∀ j∈ec,ef (a,j)+blockLen P (n+1)=qh P n j+a+k n*qc P n ∧
    ef (a,j)<blockLen P (n+1):=by
   intro a ha j hj;have oc:=(ZJ.mp hj).2;set m:=j+k n-(P.r n+1);have uT:1≤m:=by omega
   have e8:m≤P.r n-1:=by omega
   have uS:j+k n=P.r n+1+m:=by omega
   have uC:P.r n*(P.r n-1)/2<blockLen P n :=ZR ((Zw _ _).trans (Z1 _ (Yt _ _))) ew
   have uB:j*(j-1)/2≤P.r n*(P.r n-1)/2 :=Nat.div_le_div_right (zd (by omega) (by omega))
   have u6:qh P n j+a+k n*qc P n=P.r n*qc P n+qc P n+m*qc P n+j*(j-1)/2+a:=by
    unfold qh;have :(j+k n)*qc P n=P.r n*qc P n+qc P n+m*qc P n:=by rw[uS];ring
    linarith
   have ob:blockLen P (n+1)=P.r n*qc P n+P.r n*(P.r n-1)/2+blockLen P n:=by rw[←ut];unfold qh;ring
   have uX:qc P n=blockLen P n+elevOffset P n:=rfl
   have uw:blockLen P (n+1)≤qh P n j+a+k n*qc P n:=by
    have uI:blockLen P n≤m*qc P n:=by
     calc
      blockLen P n≤1*qc P n:=by rw[one_mul,uX];omega
      _ ≤ m*qc P n:=Z2 _ uT
    omega
   have ur:qh P n j+a+k n*qc P n<2*blockLen P (n+1):=by
    have uO:m*qc P n≤(P.r n-1)*qc P n :=Z2 _ e8;have uJ:qc P n+(P.r n-1)*qc P n=P.r n*qc P n:=by
     cases hrc:P.r n with
     | zero=>omega
     | succ r'=>simp[Nat.succ_mul,Nat.add_comm]
    omega
   dsimp only[ef];omega
  rw[←sum_product'];refine ZR ?_ uq
  have ev: ∀ p∈(range (blockLen P n)) ×ˢ ec,|c p.1 p.2| = g1 (ef p):=by
   intro p hp;obtain⟨ha,hj⟩:=XI.mp hp;have eH:=Z8.mp ha;have eY:p.2≤P.r n:=by
    have :=(ZJ.mp hj).2;omega
   obtain⟨eV,eG⟩:=eh p.1 eH p.2 hj;set b:=qh P n p.2+p.1;have eD:b<blockLen P (n+1):=by
    have :=(qn P hP.m_le (Ya hP) (Yb hP) n).monotone eY;omega
   have e0:(qa P).real (qb P (n+1) b∩E)=(qa P).real
     (qb P (n+1) (ef p)∩(qd P)^[blockLen P (n+1)] ⁻¹' B):=by
    have h1:=qH hP (n:=n+1) (a:=0) (t:=b) (by simpa using eD) (B:=E)
    have h2:=qH hP (n:=n+1) (a:=0) (t:=ef p)
     (by simpa using eG) (B:=(qd P)^[blockLen P (n+1)] ⁻¹' B)
    simp only[Nat.zero_add] at h1 h2;rw[←h1,←h2]
    have uo:(qd P)^[b] ⁻¹' E=(qd P)^[ef p] ⁻¹' ((qd P)^[blockLen P (n+1)] ⁻¹' B):=by
     dsimp only[E];rw[←preimage_comp,←preimage_comp,←iterate_add,←iterate_add,
      show k n*qc P n+b=b+k n*qc P n from Nat.add_comm _ _,
      show blockLen P (n+1)+ef p=ef p+blockLen P (n+1) from Nat.add_comm _ _,
      eV]
    rw[uo]
   have e4:(qa P).real (qb P (n+1) b)=(qa P).real (qb P (n+1) (ef p)):=by
    rw[qm hP (n+1) eD,qm hP (n+1) eG]
   simp only[c,g1,ql,b,e0,e4]
  have eu:((range (blockLen P n)) ×ˢ ec).image ef⊆range (blockLen P (n+1)):=by
   intro y hy;obtain⟨p,hp,rfl⟩:=XG.mp hy;obtain⟨ha,hj⟩:=XI.mp hp
   exact Z8.mpr (eh p.1 (Z8.mp ha) p.2 hj).2
  have up:InjOn ef (((range (blockLen P n)) ×ˢ ec:Finset (ℕ × ℕ)):Set (ℕ × ℕ)):=by
   intro ee ud ed eZ uW;obtain⟨ue,ub⟩:=XI.mp (ZK.mp ud);obtain⟨uh,e3⟩:=XI.mp (ZK.mp eZ)
   have eO:=Z8.mp ue;have eR:=Z8.mp uh;have uU:=(eh ee.1 eO ee.2 ub).1
   have uR:=(eh ed.1 eR ed.2 e3).1;have oa:ef (ee.1,ee.2)=ef (ed.1,ed.2):=uW
   have eE:qh P n ee.2+ee.1=qh P n ed.2+ed.1:=by omega
   have eF:ee.2=ed.2:=by
    rcases WC ee.2 ed.2 with ur | he | uZ
    · have h1:=yd P n ee.2
      have h2:qh P n (ee.2+1)≤qh P n ed.2 :=(qn P hP.m_le (Ya hP) (Yb hP) n).monotone ur
      have :blockLen P n≤qc P n:=Nat.le_add_right _ _;omega
    · exact he
    · have h1:=yd P n ed.2
      have h2:qh P n (ed.2+1)≤qh P n ee.2 :=(qn P hP.m_le (Ya hP) (Yb hP) n).monotone uZ
      have :blockLen P n≤qc P n:=Nat.le_add_right _ _;omega
   ext
   · rw[eF] at eE;omega
   · exact eF
  calc
   (∑ p∈(range (blockLen P n)) ×ˢ ec,|c p.1 p.2|)
     = ∑ p∈(range (blockLen P n)) ×ˢ ec,g1 (ef p) :=Za rfl ev
   _ = ∑ y∈((range (blockLen P n)) ×ˢ ec).image ef,g1 y :=(XK up).symm
   _ ≤ ∑ y∈range (blockLen P (n+1)),g1 y :=sum_le_sum_of_subset_of_nonneg eu (fun _ _ _=>WG _)
 linarith
private lemma qaX {u : ℕ → ℝ} {L : ℝ} (h : ∀ φ : ℕ → ℕ, StrictMono φ →
  ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (fun i => u (φ (ψ i))) atTop (nhds L)) :
 Tendsto u atTop (nhds L) := by
 by_contra ec;rw[zD] at ec;push Not at ec;obtain⟨ε,hε,Y⟩:=ec
 have eb: ∀ m:ℕ,∃ k>m,ε ≤ dist (u k) L:=fun m=>by obtain⟨k,hk,hd⟩:=Y (m+1);exact⟨k,by omega,hd⟩
 let φ : ℕ → ℕ:=fun i=>Nat.recOn i (Classical.choose (Y 0)) (fun _ prev=>Classical.choose (eb prev))
 have hφ_mono:StrictMono φ:=Zq (fun i =>(zk (eb (φ i))).1)
 have hφ_bad: ∀ i,ε ≤ dist (u (φ i)) L:=fun i=>by
  cases i with
  | zero=>exact(zk (Y 0)).2
  | succ i=>exact(zk (eb (φ i))).2
 obtain⟨ψ,_,hψ⟩:=h φ hφ_mono;obtain⟨N,hN⟩:=zD.mp hψ ε hε;exact Wz (hφ_bad (ψ N)) (hN N le_rfl)
private lemma qak {p : ℕ → Prop} (Y : ∃ᶠ i in atTop, p i) :
 ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i, p (ψ i) := by
 rw[frequently_atTop] at Y
 let ψ : ℕ → ℕ:=fun i=>Nat.recOn i (Classical.choose (Y 0))
  (fun _ prev=>Classical.choose (Y (prev+1)))
 refine⟨ψ,Zq (fun i=>?_),fun i=>?_⟩
 · have h : ψ i+1 ≤ ψ (i+1):=(zk (Y (ψ i+1))).1;omega
 · cases i with
   | zero=>exact(zk (Y 0)).2
   | succ i=>exact(zk (Y (ψ i+1))).2
private lemma qbG {P : zS} (hP : zA P)
 {t : ℕ → ℕ} (ht : ∀ᶠ n in atTop, blockLen P n ≤ t n ∧ t n < qc P n) :
 q7 P t := by
 intro N B hB;refine WT (ht.mono (fun n ⟨hlo,hhi⟩=>?_)) (by simpa using (qbr hP N B hB).add (yc hP))
 rw[norm_of_nonneg (Zc (fun _ _=>WG _))]
 set z:=t n-blockLen P n;have eh:t n=blockLen P n+z:=by omega
 have hz:z<elevOffset P n:=by unfold qc at hhi;omega
 let f:ℕ → ℝ:=fun a =>|(qa P).real (qb P n a∩(qd P)^[t n] ⁻¹' B) -
   (qa P).real (qb P n a)*(qa P).real B|
 let g:ℕ → ℝ:=fun b =>|(qa P).real (qb P n b∩(qd P)^[blockLen P n] ⁻¹' B) -
   (qa P).real (qb P n b)*(qa P).real B|
 have Y:range (blockLen P n)=range (blockLen P n-z)∪Finset.Ico (blockLen P n-z) (blockLen P n):=by
  ext a;simp only[Z8,Finset.mem_union,zw];omega
 have ec:Disjoint (range (blockLen P n-z))
  (Finset.Ico (blockLen P n-z) (blockLen P n)) :=
  X2.mpr (fun a h1 h2=>by simp only[Z8,zw] at h1 h2;omega)
 change (∑ a∈range (blockLen P n),f a) ≤
  (∑ b∈range (blockLen P n),g b)+(elevOffset P n:ℝ)/(blockLen P n:ℝ)
 conv_lhs=>rw[Y]
 rw[X8 ec];have h1:(∑ a∈range (blockLen P n-z),f a) ≤ ∑ b∈range (blockLen P n),g b:=by
  have ei: ∀ a∈range (blockLen P n-z),f a=g (a+z):=by
   intro a ha;have ef:a+z<blockLen P n:=by have :=Z8.mp ha;omega
   have ed:=qH hP ef (B:=(qd P)^[blockLen P n] ⁻¹' B)
   have eb:(qa P).real (qb P n a)=(qa P).real (qb P n (a+z)):=by rw[qm hP n (by omega),qm hP n ef]
   have eg:(qd P)^[t n] ⁻¹' B=(qd P)^[z] ⁻¹' ((qd P)^[blockLen P n] ⁻¹' B):=by
    rw[eh,iterate_add,preimage_comp]
   simp only[f,g,eg,ed,eb]
  rw[Finset.sum_congr rfl ei,←XK (fun ej _ ek _ h=>Nat.add_right_cancel h)]
  refine sum_le_sum_of_subset_of_nonneg (fun b hb=>?_) (fun _ _ _=>WG _)
  obtain⟨a,ha,rfl⟩:=XG.mp hb;exact Z8.mpr (by have :=Z8.mp ha;omega)
 have h2:(∑ a∈Finset.Ico (blockLen P n-z) (blockLen P n),f a) ≤
  (elevOffset P n:ℝ)/(blockLen P n:ℝ):=by
  refine(Zb (fun a ha =>(qaG hP n a (t n) B).trans (ys hP n (zw.mp ha).2))).trans ?_
  rw[sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one_div]
  have ee:blockLen P n-(blockLen P n-z)≤elevOffset P n:=by omega
  exact Zn (by exact_mod_cast ee) (zz _)
 exact zv h1 h2
private lemma qcZ {P : zS} (Y : zA P)
 {t : ℕ → ℕ} (ht : ∀ᶠ n in atTop, blockLen P n ≤ t n ∧ t n < blockLen P (n + 1)) :
 y5 P t := by
 intro A B hA hB;let u:ℕ → ℝ:=fun n=>(qa P).real (A∩(qd P)^[t n] ⁻¹' B)
 have eo: ∀ᶠ n in atTop,P.r n*P.r n<blockLen P n:=by
  refine((Yd Y).eventually (X9 one_pos)).mono (fun n hn=>?_)
  have eH:(0:ℝ)<(blockLen P n:ℝ) :=Nat.cast_pos.mpr (qi P Y.m_le (Ya Y) (Yb Y) n)
  have :(P.r n:ℝ)*(P.r n:ℝ)<(blockLen P n:ℝ):=by simpa[sq] using (div_lt_one eH).mp hn
  exact_mod_cast this
 have et: ∀ᶠ n in atTop,blockLen P (n+1)<(P.r n+2)*qc P n :=eo.mono (fun n hn=>by
   have eK:=qX P Y.m_le (Ya Y) (Yb Y) n
   have eT:P.r n*(P.r n-1)/2<blockLen P n :=ZR ((Zw _ _).trans (Z1 _ (Yt _ _))) hn
   have ee:blockLen P n≤qc P n:=Nat.le_add_right _ _;rw[←eK];unfold qh
   have :(P.r n+2)*qc P n=P.r n*qc P n+qc P n+qc P n:=by ring
   omega)
 refine qaX (u:=u) (L:=(qa P).real A*(qa P).real B) (fun φ hφ=>?_)
 have hφ_tend:=hφ.tendsto_atTop;by_cases ev:∃ᶠ i in atTop,t (φ i)<qc P (φ i)
 · have eE:∃ᶠ i in atTop,blockLen P (φ i)≤t (φ i)∧t (φ i)<qc P (φ i) :=
    (ev.and_eventually (hφ_tend.eventually ht)).mono (fun _ ⟨h1,h2,_⟩=>⟨h2,h1⟩)
   obtain⟨ψ,hψ,eh⟩:=qak eE;let m:ℕ → ℕ:=fun i=>φ (ψ i)
   have hm:StrictMono m:=hφ.comp hψ
   classical
   let t':ℕ → ℕ:=fun n=>if ∃ i,m i=n then t n else blockLen P n
   have eA: ∀ n,blockLen P n≤t' n∧t' n<qc P n:=fun n=>by
    dsimp only[t'];split_ifs with hex
    · obtain⟨i,rfl⟩:=hex;exact eh i
    · refine⟨le_rfl,?_⟩
      unfold qc;have :0<elevOffset P n:=by
       unfold elevOffset;have :=(Ya Y) n;have :=(Yb Y) n;exact Yv (by omega) (by omega)
      omega
   have ef:=yn Y (qbG Y (zm eA)) A B hA hB;refine⟨ψ,hψ,?_⟩
   have ey:=ef.comp hm.tendsto_atTop;refine ey.congr (fun i=>?_)
   have eg:t' (m i)=t (m i):=if_pos ⟨i,rfl⟩;dsimp only[comp_apply,u,m] at eg ⊢;rw[eg]
 · have eI: ∀ᶠ i in atTop,qc P (φ i)≤t (φ i):=by simpa only[not_frequently,not_lt] using ev
   let kφ : ℕ → ℕ:=fun i=>t (φ i)/qc P (φ i)
   by_cases ex:∃ K:ℕ,1≤K ∧ ∃ᶠ i in atTop,kφ i≤K
   · obtain⟨K,eN,es⟩:=ex
     have eu:∃ᶠ i in atTop,qc P (φ i)≤t (φ i)∧t (φ i)<(K+1)*qc P (φ i) :=
      (es.and_eventually eI).mono (fun i ⟨hkK,hgei⟩=>by
       have ee:0<qc P (φ i) :=ZQ (qi P Y.m_le (Ya Y) (Yb Y) _) (Nat.le_add_right _ _)
       refine⟨hgei,?_⟩
       have eU:qc P (φ i)*kφ i+t (φ i) % qc P (φ i)=t (φ i) :=Yp _ _;have eR:=Vg (t (φ i)) ee
       have eS:qc P (φ i)*kφ i≤qc P (φ i)*K :=Z1 _ hkK
       linarith)
     obtain⟨ψ,hψ,eh⟩:=qak eu;let m:ℕ → ℕ:=fun i=>φ (ψ i)
     have hm:StrictMono m:=hφ.comp hψ
     classical
     let t':ℕ → ℕ:=fun n=>if ∃ i,m i=n then t n else qc P n
     have eA: ∀ n,qc P n≤t' n∧t' n<(K+1)*qc P n:=fun n=>by
      dsimp only[t'];split_ifs with hex
      · obtain⟨i,rfl⟩:=hex;exact eh i
      · have ee:0<qc P n :=ZQ (qi P Y.m_le (Ya Y) (Yb Y) _) (Nat.le_add_right _ _)
        exact⟨le_rfl,lt_mul_of_one_lt_left ee (by omega)⟩
     have ef:=qaW Y K eN (zm eA) A B hA hB;refine⟨ψ,hψ,(ef.comp hm.tendsto_atTop).congr (fun i=>?_)⟩
     have eg:t' (m i)=t (m i):=if_pos ⟨i,rfl⟩;dsimp only[comp_apply,u,m] at eg ⊢;rw[eg]
   · have hkφ_tend:Tendsto kφ atTop atTop:=by
      rw[tendsto_atTop];intro M;have ew:¬∃ᶠ i in atTop,kφ i≤max 1 M:=fun hf =>ex ⟨max 1 M,ZS _ _,hf⟩
      rw[not_frequently] at ew;exact ew.mono (fun i hi=>by omega)
     have er: ∀ᶠ i in atTop,qc P (φ i)≤t (φ i)∧t (φ i)<(P.r (φ i)+2)*qc P (φ i) :=
      (eI.and ((hφ_tend.eventually ht).and (hφ_tend.eventually et))).mono
       (fun i ⟨h1,⟨_,h2⟩,h3⟩=>⟨h1,lt_trans h2 h3⟩)
     classical
     let eb:ℕ → ℕ:=fun n =>if h:∃ i,φ i=n∧kφ i≤P.r n+1 then kφ (Classical.choose h)
      else min (P.r n+1) (n+1)
     have ed: ∀ n,eb n≤P.r n+1:=fun n=>by
      dsimp only[eb];split_ifs with h
      · exact(zk h).2
      · exact min_le_left _ _
     have ec:Tendsto eb atTop atTop:=by
      rw[tendsto_atTop];intro M;obtain⟨en,eB⟩:=zl.mp (hkφ_tend.eventually (ZU M))
      obtain⟨eG,eC⟩:=zl.mp ((Ye Y).eventually (ZU M))
      refine zl.mpr ⟨max (max M eG) (φ en+1),fun n hn=>?_⟩
      dsimp only[eb];split_ifs with h
      · have eP:=(zk h).1;have eD:en≤Classical.choose h:=by
         by_contra eQ;have :=hφ.monotone (YT (not_le.mp eQ));have : φ en+1≤n:=ZP (ZT _ _) hn;omega
        exact eB _ eD
      · have h1:M≤n:=ZP (ZP (ZS _ _) (ZS _ _)) hn
        have h2:M≤P.r n:=eC n (ZP (ZP (ZT _ _) (ZS _ _)) hn);exact le_min (by omega) (by omega)
     let t':ℕ → ℕ:=fun n =>if h:∃ i,φ i=n∧kφ i≤P.r n+1 then t n else eb n*qc P n
     have ek:=qaR Y ec (zm (fun n=>by have :=ed n;omega))
     have ei:=qaR Y (k:=fun n=>eb n+1)
      (y4 ec)
      (zm (fun n=>by have :=ed n;omega))
     have ej:q7 P t':=fun N B' eM=>by
      refine WT (zm (fun n=>?_)) (by simpa using ((ek N B' eM).add (yc Y)).add (ei N B' eM))
      rw[norm_of_nonneg (Zc (fun _ _=>WG _))]
      have ee:0<qc P n :=ZQ (qi P Y.m_le (Ya Y) (Yb Y) n) (Nat.le_add_right _ _)
      have el:∃ z<qc P n,t' n=eb n*qc P n+z:=by
       dsimp only[t'];split_ifs with h
       · set i:=Classical.choose h;have hi:=zk h;have eF:eb n=kφ i:=dif_pos h;rw[eF,←hi.1]
         refine⟨t (φ i) % qc P (φ i),Vg _ (by rw[hi.1];exact ee),?_⟩
         have eL:=Yp (t (φ i)) (qc P (φ i));rw[Nat.mul_comm] at eL;exact eL.symm
       · exact⟨0,ee,(Nat.add_zero _).symm⟩
      obtain⟨z,hz,eO⟩:=el;rw[eO];exact qbs Y n (eb n) z hz B'
     have ef:=yn Y ej A B hA hB
     refine⟨id,strictMono_id,(ef.comp hφ_tend).congr' (er.mono (fun i ⟨_,hhi⟩=>?_))⟩
     have ee:0<qc P (φ i) :=ZQ (qi P Y.m_le (Ya Y) (Yb Y) _) (Nat.le_add_right _ _)
     have eJ:kφ i≤P.r (φ i)+1 :=Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul ee).mpr hhi)
     have ez:t' (φ i)=t (φ i):=dif_pos ⟨i,rfl,eJ⟩;simp only[comp_apply,id_eq,u,ez]
private lemma qbW {P : zS} (hP : zA P) {A B : Set ℝ} (hA : zi A) (hB : zi B) : Tendsto (fun t : ℕ =>
   (qa P).real (A ∩ (qd P)^[t] ⁻¹' B) - (qa P).real A * (qa P).real B)
  atTop (nhds 0) := by
 refine qaX (fun φ hφ=>?_)
 let Y:ℕ → ℕ:=fun i =>if h:1 ≤ φ i then Classical.choose (qaz hP h) else 0
 have eb: ∀ i,1 ≤ φ i → blockLen P (Y i) ≤ φ i ∧ φ i<blockLen P (Y i+1):=fun i hi=>by
  dsimp only[Y];rw[dif_pos hi];exact zk (qaz hP hi)
 have ee:Tendsto Y atTop atTop:=by
  rw[tendsto_atTop];intro M
  refine(hφ.tendsto_atTop.eventually (ZU (max 1 (blockLen P M)))).mono (fun i hi=>?_)
  have h1:1 ≤ φ i:=ZP (ZS _ _) hi;have h2:blockLen P M ≤ φ i:=ZP (ZT _ _) hi;have eo:=(eb i h1).2
  by_contra er
  have en:blockLen P (Y i+1)≤blockLen P M :=(qp P hP.m_le (Ya hP) (Yb hP)).monotone (by omega)
  omega
 have ec: ∀ i:ℕ,∃ j>i,1 ≤ φ j∧Y i<Y j:=fun i=>by
  obtain⟨J,hJ⟩:=zl.mp ((hφ.tendsto_atTop.eventually (ZU 1)).and (ee.eventually (ZU (Y i+1))))
  exact⟨max (i+1) J,by omega,(hJ _ (ZT _ _)).1,(hJ _ (ZT _ _)).2⟩
 obtain⟨ek,ei⟩:=(hφ.tendsto_atTop.eventually (ZU 1)).exists
 let ψ : ℕ → ℕ:=fun r=>Nat.recOn r ek (fun _ prev=>Classical.choose (ec prev))
 have hψ : StrictMono ψ:=Zq (fun r =>(zk (ec (ψ r))).1)
 have hψ1: ∀ r,1 ≤ φ (ψ r):=fun r=>by
  cases r with
  | zero=>exact ei
  | succ r=>exact(zk (ec (ψ r))).2.1
 have ed:StrictMono (fun r=>Y (ψ r)):=Zq (fun r =>(zk (ec (ψ r))).2.2)
 classical
 let t':ℕ → ℕ:=fun n =>if h:∃ r,Y (ψ r)=n then φ (ψ (Classical.choose h)) else blockLen P n
 have el: ∀ n,blockLen P n≤t' n∧t' n<blockLen P (n+1):=fun n=>by
  dsimp only[t'];split_ifs with h
  · set r:=Classical.choose h;have hr:Y (ψ r)=n:=zk h;rw[←hr];exact eb (ψ r) (hψ1 r)
  · exact⟨le_rfl,(qp P hP.m_le (Ya hP) (Yb hP)) (ze n)⟩
 have ef:=(qcZ hP (zm el) A B hA hB).sub_const ((qa P).real A*(qa P).real B);rw[sub_self] at ef
 refine⟨ψ,hψ,(ef.comp ed.tendsto_atTop).congr (fun r=>?_)⟩
 have ej:∃ r',Y (ψ r')=Y (ψ r):=⟨r,rfl⟩;have eg:Classical.choose ej=r:=ed.injective (zk ej)
 have eh:t' (Y (ψ r)) = φ (ψ r):=by dsimp only[t'];rw[dif_pos ej,eg]
 simp only[comp_apply,eh]
private noncomputable def y6 (P : zS) : ℤ → ℝ → ℝ
 | Int.ofNat t=>(qd P)^[t]
 | Int.negSucc t=>(qf P)^[t+1]
private lemma qc5 {P : zS} (Y : zA P) (z : ℤ) : Measurable (y6 P z) := by
 cases z with
 | ofNat t=>exact(qao Y).iterate t
 | negSucc t=>exact(q2 Y).iterate (t+1)
private def yF (P : zS) : Set ℝ :=Set.Ico 0 (qq P)\⋃ t:ℕ,{(qd P)^[t] 0}
private lemma qcE (P : zS) : zi (yF P) :=Xh.diff (Xf (fun _=>Wh _))
private lemma qbt {P : zS} (hP : zA P) : qa P (yF P) = 1 := by
 have :=qo hP;have ec:qa P (Set.Ico 0 (qq P))=1:=by
  rw[qY Set.Subset.rfl,volume_Ico,sub_zero,ENNReal.inv_mul_cancel (Xv.mpr (yH hP)).ne' Xx]
 have Y: ∀ y:ℝ,qa P {y}=0:=fun y=>by
  unfold qa
  rw[MeasureTheory.Measure.smul_apply,smul_eq_mul,ZZ (Wh y),W2 z5 volume_singleton,mul_zero]
 have eb:qa P (⋃ t:ℕ,{(qd P)^[t] 0})=0 :=measure_iUnion_null (fun t=>Y _)
 rw[yF,W1 eb,ec]
private lemma qcq {P : zS} (Y : zA P) (t : ℕ) {x : ℝ} (hx : x ∈ Set.Ico 0 (qq P)) :
 (qd P)^[t] x ∈ Set.Ico 0 (qq P) := by
 induction t with
 | zero=>exact hx
 | succ t ih=>rw[Zm];exact(qas Y ih).1
private lemma qbu {P : zS} (Y : zA P) {x : ℝ} (hx : x ∈ yF P) : qd P x ∈ yF P := by
 obtain⟨ed,ef⟩:=hx;obtain⟨eb,ee⟩:=qas Y ed;refine⟨eb,fun ec=>ef ?_⟩
 obtain⟨t,ht⟩:=ZN.mp ec;rw[XW] at ht
 cases t with
 | zero=>exact(ee ht).elim
 | succ s =>
  rw[Zm] at ht;have eg:(0:ℝ)∈Set.Ico 0 (qq P):=⟨le_rfl,yH Y⟩;have eh:=qcq Y s eg
  have ei:x=(qd P)^[s] 0:=by have :=congrArg (qf P) ht;rwa[ym Y ed,ym Y eh] at this
  exact ZN.mpr ⟨s,ei⟩
private lemma qbv {P : zS} (hP : zA P) {x : ℝ} (hx : x ∈ yF P) : qf P x ∈ yF P := by
 obtain⟨ec,Y⟩:=hx;have ed:x≠0:=fun h=>Y (ZN.mpr ⟨0,h⟩)
 refine⟨qds hP ec,fun eb=>Y ?_⟩
 obtain⟨t,ht⟩:=ZN.mp eb;rw[XW] at ht;refine ZN.mpr ⟨t+1,?_⟩
 rw[XW,Zm,←ht,qbo hP ec ed]
private lemma qbh {P : zS} (Y : zA P) (z : ℤ) {x : ℝ} (hx : x ∈ yF P) : y6 P z x ∈ yF P := by
 cases z with
 | ofNat t =>
  dsimp only[y6]
  induction t with
  | zero=>exact hx
  | succ t ih=>rw[Zm];exact qbu Y ih
 | negSucc t =>
  dsimp only[y6]
  induction t with
  | zero=>exact qbv Y hx
  | succ t ih=>rw[Zm];exact qbv Y ih
private lemma qdg {P : zS} (Y : zA P) (z : ℤ) {x : ℝ} (hx : x ∈ yF P) :
 y6 P z (qd P x) = y6 P (z + 1) x := by
 cases z with
 | ofNat t =>
  change (qd P)^[t] (qd P x)=(qd P)^[t+1] x;rw[iterate_succ_apply]
 | negSucc t =>
  cases t with
  | zero =>
   change qf P (qd P x)=x;exact ym Y hx.1
  | succ s =>
   have :Int.negSucc (s+1)+1=Int.negSucc s:=rfl;rw[this];change (qf P)^[s+2] (qd P x)=(qf P)^[s+1] x
   rw[iterate_succ_apply,ym Y hx.1]
private lemma qdl {P : zS} (hP : zA P) (z : ℤ) (t : ℕ) {x : ℝ} (Y : x ∈ yF P) :
 y6 P (z + (t : ℤ)) x = (qd P)^[t] (y6 P z x) := by
 induction t generalizing x with
 | zero=>simp
 | succ t ih =>
  have eb: ∀ w:ℤ,qd P (y6 P w x)=y6 P (w+1) x:=fun w=>by
   cases w with
   | ofNat a=>exact(Zm (qd P) a x).symm
   | negSucc a =>
    cases a with
    | zero =>
     exact qbo hP Y.1 (fun h0=>Y.2 (ZN.mpr ⟨0,h0⟩))
    | succ b =>
     have hy:(qf P)^[b+1] x∈yF P :=qbh hP (Int.negSucc b) Y
     change qd P ((qf P)^[b+2] x)=(qf P)^[b+1] x
     rw[Function.iterate_succ_apply' (qf P),qbo hP hy.1 (fun h0=>hy.2 (ZN.mpr ⟨0,h0⟩))]
  rw[Zm,←ih Y,eb (z+(t:ℤ))];congr 1;omega
private lemma qaA {P : zS} (Y : zA P)
 {n₁ n₂ a : ℕ} (ee : n₁ ≤ n₂) (ha : a < blockLen P n₁) {x : ℝ} (hx : x ∈ qb P n₁ a) :
 ∃ b : ℕ, b < blockLen P n₂ ∧ blockLen P n₁ - a ≤ blockLen P n₂ - b ∧ x ∈ qb P n₂ b ∧
  (dualBlockA P n₂).getD b false = (dualBlockA P n₁).getD a false := by
 induction n₂ with
 | zero=>cases Nat.eq_zero_of_le_zero ee;exact⟨a,ha,le_rfl,hx,rfl⟩
 | succ m ih =>
  rcases eq_or_lt_of_le ee with rfl | ej
  · exact⟨a,ha,le_rfl,hx,rfl⟩
  · obtain⟨b,hb,ei,eb,ed⟩:=ih (by omega)
    rw[qC P Y.m_le (Ya Y) (Yb Y) m hb] at eb;simp only[ZN,Z8] at eb;obtain⟨j,hj,ef⟩:=eb
    have ec:j≤P.r m:=by omega
    have eh:=qX P Y.m_le (Ya Y) (Yb Y) m;have eg:=(qn P Y.m_le (Ya Y) (Yb Y) m).monotone ec
    refine⟨qh P m j+b,by omega,by omega,ef,?_⟩
    rw[qcp P Y.m_le (Ya Y) (Yb Y) m ec hb,ed]
private lemma qbD {P : zS} (hP : zA P)
 {n a₁ a₂ : ℕ} (ec : a₁ < blockLen P n) (ed : a₂ < blockLen P n)
 {x : ℝ} (Y : x ∈ qb P n a₁) (eb : x ∈ qb P n a₂) : a₁ = a₂ := by
 by_contra ee
 exact X1.mp ((qz P hP.m_le (Ya hP) (Yb hP) n).2 (ZK.mpr (Z8.mpr ec)) (ZK.mpr (Z8.mpr ed)) ee) Y eb
private noncomputable def qaB (P : zS) (x : ℝ) : Bool :=
 open Classical in
 if h:∃ p:ℕ × ℕ,p.2<blockLen P p.1∧x∈qb P p.1 p.2 then
  (dualBlockA P (Classical.choose h).1).getD (Classical.choose h).2 false
 else false
private lemma qab {P : zS} (hP : zA P)
 {n a : ℕ} (ha : a < blockLen P n) {x : ℝ} (hx : x ∈ qb P n a) :
 qaB P x = (dualBlockA P n).getD a false := by
 classical
 have ed:∃ p:ℕ × ℕ,p.2<blockLen P p.1∧x∈qb P p.1 p.2:=⟨(n,a),ha,hx⟩;simp only[qaB,dif_pos ed]
 set p:=Classical.choose ed;obtain⟨ei,eh⟩:=zk ed
 obtain⟨el,eg,_,Y,ec⟩:=qaA hP (Nat.le_max_left p.1 n) ei eh
 obtain⟨ek,ee,_,eb,ef⟩:=qaA hP (Nat.le_max_right p.1 n) ha hx;have ej:=qbD hP eg ee Y eb
 rw[←ec,ej,ef]
private lemma qc0 {P : zS} (hP : zA P) : Measurable (qaB P) := by
 have eb:qaB P ⁻¹' ({true}:Set Bool) = ⋃ n:ℕ,⋃ a∈(range (blockLen P n)).filter
   (fun a=>(dualBlockA P n).getD a false=true),qb P n a:=by
  ext x;simp only[Set.mem_preimage,Set.mem_singleton_iff,Set.mem_iUnion,ZJ,Z8];constructor
  · intro hx
    classical
    by_cases hex:∃ p:ℕ × ℕ,p.2<blockLen P p.1∧x∈qb P p.1 p.2
    · obtain⟨ha,ec⟩:=zk hex;exact⟨_,_,⟨ha,by rwa[←qab hP ha ec]⟩,ec⟩
    · unfold qaB at hx;rw[dif_neg hex] at hx;cases hx
  · rintro⟨n,a,⟨ha,hs⟩,hxa⟩;rw[qab hP ha hxa,hs]
 have Y:zi (qaB P ⁻¹' ({true}:Set Bool)):=by
  rw[eb];exact Xf (fun n =>measurableSet_biUnion _ (fun a _=>qA P n a))
 intro S _;have :S = ∅ ∨ S={true}∨S={false}∨S=Set.univ:=by
  by_cases ht:true∈S <;> by_cases hf:false∈S
  · exact Or.inr (Or.inr (Or.inr (eq_univ_of_forall (fun b=>by cases b <;> assumption))))
  · exact Or.inr (Or.inl (Set.ext (fun b=>by cases b <;> simp[ht,hf])))
  · exact Or.inr (Or.inr (Or.inl (Set.ext (fun b=>by cases b <;> simp[ht,hf]))))
  · exact Or.inl (eq_empty_of_forall_notMem (fun b=>by cases b <;> assumption))
 rcases this with rfl | rfl | rfl | rfl
 · simp
 · exact Y
 · have :({false}:Set Bool)=({true}:Set Bool)ᶜ:=by ext b;cases b <;> simp
   rw[this,preimage_compl];exact Y.compl
 · exact MeasurableSet.univ
private noncomputable def qZ (P : zS) (x : ℝ) : ℤ → Bool :=fun z=>qaB P (y6 P z x)
private lemma qcM {P : zS} (Y : zA P) : Measurable (qZ P) :=
 measurable_pi_iff.mpr (fun z=>(qc0 Y).comp (qc5 Y z))
private lemma qdv {P : zS} (Y : zA P) {x : ℝ} (hx : x ∈ yF P) : qZ P (qd P x) = shift (qZ P x) := by
 ext z;exact congrArg (qaB P) (qdg Y z hx)
private lemma qa5 {P : zS} (Y : zA P) (t : ℕ) {x : ℝ} (hx : x ∈ yF P) :
 qZ P ((qd P)^[t] x) = shift^[t] (qZ P x) := by
 induction t generalizing x with
 | zero=>rfl
 | succ t ih =>
  rw[iterate_succ_apply,ih (qbu Y hx),qdv Y hx,iterate_succ_apply]
private lemma yX {P : zS} (Y : zA P)
 {n a t : ℕ} (eb : a + t < blockLen P n) {y : ℝ} (hy : y ∈ qb P n a) :
 (qd P)^[t] y ∈ qb P n (a + t) := by
 induction t with
 | zero=>simpa using hy
 | succ t ih =>
  rw[Zm,show a+(t+1)=(a+t)+1 by omega]
  exact qaa Y (by omega) (ih (by omega))
private lemma qdb {P : zS} (hP : zA P) (q : ℕ) {y : ℝ} (hy : y ∈ Set.Ico 0 (qq P)) :
 ∃ n a : ℕ, a + q < blockLen P n ∧ y ∈ qb P n a := by
 induction q with
 | zero =>
  obtain⟨n,a,ha,en⟩:=yE hP hy;exact⟨n,a,by omega,en⟩
 | succ q ih =>
  obtain⟨Y,eg,ed,ec⟩:=ih;have hz:(qd P)^[q] y∈qb P Y (eg+q) :=yX hP ed ec
  obtain⟨eb,eo,el,ee⟩ :=yE hP (qB hP Y ed hz)
  obtain⟨b,hb,ei,ef,_⟩:=qaA hP (Nat.le_max_left Y eb) (by omega) ec
  obtain⟨c,hc,ek,eh,_⟩:=qaA hP (Nat.le_max_right Y eb) (by omega) ee
  have ej:(qd P)^[q] y∈qb P (max Y eb) (b+q) :=yX hP (by omega) ef
  have er:b+q=c:=qbD hP (by omega) hc ej eh
  exact⟨max Y eb,b,by omega,ef⟩
private lemma qcr {P : zS} (hP : zA P) {x : ℝ} (hx : x ∈ yF P) : qZ P x ∈ Xp P := by
 intro j q;have hy:y6 P j x∈Set.Ico 0 (qq P) :=(qbh hP j hx).1;obtain⟨n,a,eh,ef⟩:=qdb hP q hy
 refine⟨n,?_⟩
 have Y:(dualBlockA P n).length=blockLen P n:=rfl
 have eg:extractWord (qZ P x) j q=((dualBlockA P n).drop a).take q:=by
  refine List.ext_getElem ?_ (fun i eb ed=>?_)
  · rw[qe,List.length_take,List.length_drop,Y];omega
  · have ee:i<q:=by rwa[qe] at eb
    rw[qx _ j q i ee,List.getElem_take,List.getElem_drop];change qaB P (y6 P (j+(i:ℤ)) x)=_
    rw[qdl hP j i hx];have ec:=yX hP (a:=a) (t:=i) (by omega) ef
    rw[qab hP (by omega) ec,List.getD_eq_getElem?_getD,zL (by rw[Y];omega),Option.getD_some]
 rw[eg,qg]
 exact⟨a,by rw[List.length_take,List.length_drop,Y];omega,by
  congr 1;rw[List.length_take,List.length_drop,Y];omega⟩
private lemma qaO {P : zS} (hP : zA P) : ∃ μ : ZV (ℤ → Bool),IsStrictlyErgodicSubshift (Xp P) μ ∧
   IsStronglyMixingMeasure μ := by
 have :=qo hP;have eb:=qcM hP;have es:=qU hP
 let μ : ZV (ℤ → Bool) :=MeasureTheory.Measure.map (qZ P) (qa P)
 have ec:qa P (yF P)ᶜ = 0 :=(prob_compl_eq_zero_iff (qcE P)).mpr (qbt hP)
 have ei:XY μ :=(MeasureTheory.Measure.isProbabilityMeasure_map_iff eb.aemeasurable).mpr this
 have eh:=qL P hP.m_le (Ya hP) (Yb hP);have hμX : μ (Xp P)=1:=by
  rw[XB eb eh.1.measurableSet]
  exact WB prob_le_one ((qbt hP).symm.le.trans (Zi (fun x hx=>qcr hP hx)))
 have Y: ∀(t:ℕ) {E:Set (ℤ → Bool)},zi E → ∀{A:Set ℝ},zi A → qa P (A∩qZ P ⁻¹' (shift^[t] ⁻¹' E)) =
   qa P (A∩(qd P)^[t] ⁻¹' (qZ P ⁻¹' E)):=by
  intro t E _ A _
  refine measure_congr (eventually_iff_exists_mem.mpr ⟨yF P,mem_ae_iff.mpr ec,fun x hx=>?_⟩)
  exact propext ⟨fun ⟨h1,h2⟩=>⟨h1,by
   change qZ P ((qd P)^[t] x)∈E
   rw[qa5 hP t hx];exact h2⟩,
   fun ⟨h1,h2⟩=>⟨h1,by
    change shift^[t] (qZ P x)∈E
    rw[←qa5 hP t hx];exact h2⟩⟩
 have ed:zo shift μ μ:=by
  refine⟨qap.measurable,MeasureTheory.Measure.ext (fun E hE=>?_)⟩
  rw[MeasureTheory.Measure.map_apply qap.measurable hE,XB eb (qap.measurable hE),XB eb hE]
  have h1:=Y 1 hE MeasurableSet.univ;simp only[Set.univ_inter,iterate_one] at h1
  rw[h1,es.measure_preimage (eb hE).nullMeasurableSet]
 have eg:Xj (Xp P) μ:=⟨ei,hμX,ed⟩;have eo:IsStronglyMixingMeasure μ:=by
  intro A B hA hB;have en:zi (qZ P ⁻¹' A):=eb hA;have er:zi (qZ P ⁻¹' B):=eb hB
  have ej:=qbW hP en er
  have el:Tendsto
   (fun t:ℕ=>(qa P).real (qZ P ⁻¹' A∩(qd P)^[t] ⁻¹' (qZ P ⁻¹' B)))
   atTop
   (nhds ((qa P).real (qZ P ⁻¹' A)*(qa P).real (qZ P ⁻¹' B))):=by
   simpa using ej.add_const ((qa P).real (qZ P ⁻¹' A)*(qa P).real (qZ P ⁻¹' B))
  have ek:=(continuous_ofReal.tendsto _).comp el
  have ef:Tendsto (fun t=>μ (A∩shift^[t] ⁻¹' B)) atTop _ :=ek.congr (fun t=>by
    dsimp only[comp_apply,μ]
    rw[MeasureTheory.Measure.map_apply eb (hA.inter ((qap.measurable.iterate t) hB)),
     Set.preimage_inter,Y t hB en,Zg,
     ofReal_toReal (ZW _ _)])
  have ee:ENNReal.ofReal ((qa P).real (qZ P ⁻¹' A)*(qa P).real (qZ P ⁻¹' B)) = μ A * μ B:=by
   dsimp only[μ]
   rw[ENNReal.ofReal_mul MeasureTheory.measureReal_nonneg,MeasureTheory.measureReal_def,Zg,
    ofReal_toReal (ZW _ _),
    ofReal_toReal (ZW _ _),
    XB eb hA,XB eb hB]
  rwa[ee] at ef
 exact⟨μ,⟨qa4 hP,eg,fun ν hν=>qaP hP eg hν⟩,eo⟩
end

/-- Measure-theoretic strong mixing implies measure-theoretic weak mixing (Cesaro correlation
decay) for every Borel probability measure on `Int -> Bool`. -/
theorem isWeaklyMixing_of_isStronglyMixing {μ : MeasureTheory.Measure (ℤ → Bool)}
    [MeasureTheory.IsProbabilityMeasure μ] (hmix : IsStronglyMixingMeasure μ) :
    IsWeaklyMixingMeasure μ := by
 intro A B hA hB;let a:ℕ → ℝ:=fun t=>|(μ (A∩shift^[t] ⁻¹' B)).toReal-(μ A).toReal*(μ B).toReal|
 have eb:Filter.Tendsto a Filter.atTop (nhds 0):=by
  have h1:Filter.Tendsto (fun t=>(μ (A∩shift^[t] ⁻¹' B)).toReal)
   Filter.atTop (nhds ((μ A * μ B).toReal)) :=
   (ENNReal.tendsto_toReal (WZ (ZW μ A) (ZW μ B))).comp (hmix A B hA hB)
  rw[WX] at h1;simpa[a] using (h1.sub_const ((μ A).toReal*(μ B).toReal)).abs
 rw[zD];intro ε hε;obtain⟨M,hM⟩:=zD.mp eb (ε / 2) (YV hε);have ed: ∀ t,a t≤1:=fun t=>by
  have h0:0≤(μ (A∩shift^[t] ⁻¹' B)).toReal:=ENNReal.toReal_nonneg
  have h1:(μ (A∩shift^[t] ⁻¹' B)).toReal≤1:=ENNReal.toReal_le_of_le_ofReal zero_le_one
   (by simpa using (MeasureTheory.prob_le_one (μ:=μ)))
  have h2:0≤(μ A).toReal*(μ B).toReal:=by positivity
  have h3:(μ A).toReal*(μ B).toReal≤1:=mul_le_one₀
   (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using MeasureTheory.prob_le_one))
   ENNReal.toReal_nonneg
   (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using MeasureTheory.prob_le_one))
  dsimp only[a];rw[abs_le];constructor <;> linarith
 obtain⟨eg,ee⟩:=exists_nat_gt (2*(M:ℝ) / ε);refine⟨max (M+1) eg,fun N hN=>?_⟩
 have ei:M≤N:=by omega
 have Y:(0:ℝ)<(N:ℝ):=Nat.cast_pos.mpr (by omega)
 rw[Real.dist_eq,sub_zero,abs_of_nonneg (YQ (YS.mpr Y.le) (Zc (fun _ _=>WG _)))]
 have ec:(∑ t∈Finset.range N,a t)≤(M:ℝ)+(N:ℝ)*(ε / 2):=by
  have hu:Finset.range N=Finset.range M∪Finset.Ico M N:=by
   ext t;simp only[Z8,Finset.mem_union,zw];omega
  have hd:Disjoint (Finset.range M) (Finset.Ico M N) :=X2.mpr (fun t h1 h2=>by
    simp only[Z8,zw] at h1 h2;omega)
  rw[hu,X8 hd];have ej:(∑ t∈Finset.range M,a t)≤(M:ℝ):=by refine(Zb (fun t _=>ed t)).trans ?_;simp
  have ek:(∑ t∈Finset.Ico M N,a t)≤(N:ℝ)*(ε / 2):=by
   refine(Zb (g:=fun _=>ε / 2) (fun t ht=>?_)).trans ?_
   · have :=hM t (zw.mp ht).1;rw[Z5,sub_zero,zE (WG _)] at this;exact this.le
   · simp only[Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
     exact Zp (by exact_mod_cast Yt N M) (by positivity)
  linarith
 have eh:(M:ℝ)/(N:ℝ) < ε / 2:=by
  rw[Wo Y];have ef:2*(M:ℝ) / ε < (N:ℝ) :=ZQ ee (Zs.mpr (ZP (ZT _ _) hN));have :=(Wo hε).mp ef
  linarith
 calc
  ((N:ℝ)⁻¹) * ∑ t∈Finset.range N,a t≤((N:ℝ)⁻¹)*((M:ℝ)+(N:ℝ)*(ε / 2)) :=Zo ec (YS.mpr Y.le)
  _ = (M:ℝ)/(N:ℝ) + ε / 2:=by field_simp
  _ < ε:=by linarith

/-- Measure-theoretic strong mixing implies total ergodicity (ergodicity of `shift^[k]` for all
`k >= 1`) for every shift-invariant Borel probability measure on `Int -> Bool`. -/
theorem isTotallyErgodic_of_isStronglyMixing {μ : MeasureTheory.Measure (ℤ → Bool)}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hmp : MeasureTheory.MeasurePreserving shift μ μ) (hmix : IsStronglyMixingMeasure μ) :
    IsTotallyErgodicMeasure μ := by
 intro k hk;refine⟨hmp.iterate k,fun E hE ec=>?_⟩
 have eb: ∀ m:ℕ,μ (E∩shift^[m*k] ⁻¹' E) = μ E:=fun m=>by
  have :shift^[m*k] ⁻¹' E=E:=by
   induction m with
   | zero=>simp
   | succ m ih =>
    rw[Nat.succ_mul,Nat.add_comm,Function.iterate_add,Set.preimage_comp,ec,ih]
  rw[this,Set.inter_self]
 have ed:Filter.Tendsto (fun m:ℕ=>m*k) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.mpr (fun M=>zl.mpr ⟨M,fun m hm=>ZP hm (Nat.le_mul_of_pos_right m hk)⟩)
 have Y:Filter.Tendsto (fun _:ℕ=>μ E) Filter.atTop (nhds (μ E * μ E)):=by
  simpa only[Function.comp_def,eb] using (hmix E E hE hE).comp ed
 have ef : μ E = μ E * μ E:=tendsto_nhds_unique tendsto_const_nhds Y
 have hr:(μ E).toReal*((μ E).toReal-1)=0:=by
  have :=congrArg ENNReal.toReal ef;rw[WX] at this;linarith
 rcases mul_eq_zero.mp hr with h0 | h1
 · exact Or.inl (((ENNReal.toReal_eq_zero_iff (μ E)).mp h0).resolve_right (ZW μ E))
 · have ee : μ E=1:=by
    have :(μ E).toReal=1:=by linarith
    rw[←ENNReal.ofReal_toReal (ZW μ E),this,ENNReal.ofReal_one]
   exact Or.inr ((MeasureTheory.prob_compl_eq_zero_iff hE).mpr ee)
section
open MeasureTheory Filter Finset Set Real Function ENNReal
private lemma ye {μ : ZV (ℤ → Bool)} (eb : zo shift μ μ) (k : ℤ) {U : Set (ℤ → Bool)} (hU : zi U) :
 μ (shiftInt k ⁻¹' U) = μ U := by
 cases k with
 | ofNat t =>
  have ec:shiftInt (Int.ofNat t)=shift^[t]:=by ext x i;simp[shiftInt,qw]
  rw[ec,(eb.iterate t).measure_preimage hU.nullMeasurableSet]
 | negSucc t =>
  have Y:shift^[t+1] ⁻¹' (shiftInt (Int.negSucc t) ⁻¹' U)=U:=by
   ext x;simp only[z4];have :shiftInt (Int.negSucc t) (shift^[t+1] x)=x:=by
    ext i;simp only[shiftInt,qw];congr 1;omega
   rw[this]
  have hm:zi (shiftInt (Int.negSucc t) ⁻¹' U) :=(qP _).measurable hU
  rw[←(eb.iterate (t+1)).measure_preimage hm.nullMeasurableSet,Y]
end

/-- Every shift-invariant Borel probability measure supported on a minimal subshift has full
topological support: every open set meeting `X` has strictly positive measure. -/
theorem measure_pos_of_isMinimalSubshift {X : Set (ℤ → Bool)}
    {μ : MeasureTheory.Measure (ℤ → Bool)}
    (hmin : IsMinimalSubshift X) (hμ : IsShiftInvariantProbOn X μ)
    {U : Set (ℤ → Bool)} (hU : IsOpen U) (hne : (X ∩ U).Nonempty) :
    0 < μ U := by
 have :=hμ.1;have Y:X ⊆ ⋃ k:ℤ,shiftInt k ⁻¹' U:=fun x hx=>by
  obtain⟨k,hk⟩:=hmin.2 x hx U hU hne;exact ZN.mpr ⟨k,hk⟩
 obtain⟨F,hF⟩:=hmin.1.1.isCompact.elim_finite_subcover
  (fun k:ℤ=>shiftInt k ⁻¹' U) (fun k:ℤ=>hU.preimage (qP k)) Y
 by_contra h0;have ec : μ U=0:=nonpos_iff_eq_zero.mp (not_lt.mp h0)
 have eb : μ X=0:=nonpos_iff_eq_zero.mp
  ((Zi hF).trans ((Y6 F _).trans (by simp[ye hμ.2.2 _ hU.measurableSet,ec])))
 exact one_ne_zero (hμ.2.1.symm.trans eb)

/-- Every minimal subshift admitting a shift-invariant measure-theoretically strongly mixing Borel
probability measure is topologically strongly mixing and topologically weakly mixing. -/
theorem isTopologicallyMixing_of_minimal_stronglyMixing {X : Set (ℤ → Bool)}
    {μ : MeasureTheory.Measure (ℤ → Bool)}
    (hmin : IsMinimalSubshift X) (hμ : IsShiftInvariantProbOn X μ)
    (hmix : IsStronglyMixingMeasure μ) :
    IsTopologicallyMixing X ∧ IsTopologicallyWeaklyMixing X := by
 have :=hμ.1;have ee:IsTopologicallyMixing X:=by
  intro U V hU hV er el
  have es:0 < μ U * μ V :=ENNReal.mul_pos (measure_pos_of_isMinimalSubshift hmin hμ hU er).ne'
    (measure_pos_of_isMinimalSubshift hmin hμ hV el).ne'
  obtain⟨T,hT⟩:=zl.mp ((hmix U V hU.measurableSet hV.measurableSet).eventually (Ioi_mem_nhds es))
  refine⟨T,fun t ht=>?_⟩
  have Y : μ Xᶜ = 0 :=(MeasureTheory.prob_compl_eq_zero_iff hmin.1.1.measurableSet).mpr hμ.2.1
  have ec:0 < μ (X∩U∩shift^[t] ⁻¹' V):=by
   have ex : μ (U∩shift^[t] ⁻¹' V) = μ (X∩U∩shift^[t] ⁻¹' V):=by
    have ew:(U∩shift^[t] ⁻¹' V)\(X∩U∩shift^[t] ⁻¹' V)⊆Xᶜ :=
     fun x ⟨⟨_,_⟩,hnx⟩ hxX=>hnx ⟨⟨hxX,‹_›⟩,‹_›⟩
    have eb:X∩U∩shift^[t] ⁻¹' V⊆U∩shift^[t] ⁻¹' V :=fun x ⟨⟨_,h1⟩,h2⟩=>⟨h1,h2⟩
    refine WB ?_ (Zi eb)
    calc
     μ (U∩shift^[t] ⁻¹' V)
       = μ ((X∩U∩shift^[t] ⁻¹' V)∪((U∩shift^[t] ⁻¹' V)\(X∩U∩shift^[t] ⁻¹' V))):=by
        rw[Set.union_sdiff_cancel eb]
     _ ≤ μ (X∩U∩shift^[t] ⁻¹' V) + μ ((U∩shift^[t] ⁻¹' V)\(X∩U∩shift^[t] ⁻¹' V)) :=Y4 _ _
     _ ≤ μ (X∩U∩shift^[t] ⁻¹' V)+0 :=zu ((Zi ew).trans Y.le) _
     _ = μ (X∩U∩shift^[t] ⁻¹' V):=add_zero _
   rw[←ex];exact hT t ht
  exact MeasureTheory.nonempty_of_measure_ne_zero ec.ne'
 refine⟨ee,fun eo ev eu en ej eg ei ef h1 h2 h3 h4=>?_⟩
 obtain⟨et,eh⟩:=ee eo ev ej eg h1 h2;obtain⟨ek,ed⟩:=ee eu en ei ef h3 h4
 exact⟨max et ek,eh _ (ZS _ _),ed _ (ZT _ _)⟩

/-- Every non-Dirac shift-invariant strongly mixing Borel probability measure on `Int -> Bool` is
non-atomic (`mu {x} = 0` for all `x`), and every support set `X` with `mu X = 1` is uncountable. -/
theorem noAtoms_of_stronglyMixing {μ : MeasureTheory.Measure (ℤ → Bool)}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hmp : MeasureTheory.MeasurePreserving shift μ μ) (hmix : IsStronglyMixingMeasure μ)
    (hnondirac : ∀ x : ℤ → Bool, μ {x} < 1) :
    ∀ x : ℤ → Bool, μ {x} = 0 := by
 intro x;have ee:zi ({x}:Set (ℤ → Bool)):=isClosed_singleton.measurableSet;by_contra eg
 have et:0 < μ {x}:=pos_iff_ne_zero.mpr eg;have en : μ {x}<1:=hnondirac x
 have eb : μ {x} * μ {x} < μ {x}:=by
  rw[←ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top (MeasureTheory.measure_ne_top _ _)
   (ZW _ _)) (ZW _ _),WX]
  have ec:0<(μ {x}).toReal :=ENNReal.toReal_pos eg (ZW _ _);have es:(μ {x}).toReal<1:=by
   have :=(ENNReal.toReal_lt_toReal (ZW _ _) ENNReal.one_ne_top).mpr en;simpa using this
  nlinarith
 obtain⟨T,hT⟩:=zl.mp ((hmix {x} {x} ee ee).eventually (X9 eb))
 have ef: ∀ t≥max 1 T,shift^[t] x≠x:=fun t ht er=>by
  have ed:({x}:Set (ℤ → Bool))∩shift^[t] ⁻¹' {x}={x} :=
   Set.inter_eq_left.mpr (fun y hy=>by rw[XW.mp hy];exact er)
  have :=hT t (ZP (ZT _ _) ht);rw[ed] at this;exact lt_irrefl _ this
 let M:=max 1 T
 have ei: ∀ a b:ℕ,a≠b → Disjoint (shiftInt (↑(a*M):ℤ) ⁻¹' ({x}:Set (ℤ → Bool)))
   (shiftInt (↑(b*M):ℤ) ⁻¹' ({x}:Set (ℤ → Bool))):=by
  intro a b eh;refine X1.mpr (fun y ek ej=>?_)
  rw[z4,XW] at ek ej
  wlog hlt:a<b generalizing a b
  · exact this b a eh.symm ej ek (by omega)
  have hd:M≤(b-a)*M:=Nat.le_mul_of_pos_left M (by omega)
  refine ef ((b-a)*M) hd ?_
  have Y:a*M+(b-a)*M=b*M:=by rw[←Nat.add_mul,Nat.add_comm,Z0 hlt.le]
  ext i;have hl:shift^[(b-a)*M] x i=y (i+↑((b-a)*M)+↑(a*M)):=by rw[←ek,qw,shiftInt]
  have hr:x i=y (i+↑(b*M)):=by rw[←ej,shiftInt]
  rw[hl,hr];congr 1;have :((a*M:ℕ):ℤ)+((b-a)*M:ℕ)=((b*M:ℕ):ℤ):=by exact_mod_cast Y
  omega
 have ec:0<(μ {x}).toReal:=ENNReal.toReal_pos eg (ZW _ _)
 obtain⟨K,hK⟩:=exists_nat_gt (1/(μ {x}).toReal);have eo:(K:ℝ)*(μ {x}).toReal≤1:=by
  have el : μ (⋃ a∈Finset.range K,shiftInt (↑(a*M):ℤ) ⁻¹' ({x}:Set (ℤ → Bool)))≤1 :=
   MeasureTheory.prob_le_one
  rw[MeasureTheory.measure_biUnion_finset (fun a _ b _ eh=>ei a b eh)
   (fun a _=>(qP _).measurable ee)] at el
  simp only[ye hmp _ ee,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at el
  have :=ENNReal.toReal_mono ENNReal.one_ne_top el;simpa[WX] using this
 have :=(Wo ec).mp hK;linarith

/-- **Theorem 1 (Dynamical Properties of Every Admissible Dual-Block Minimal Elevated Staircase).**
For every `AdmissibleSchedule P`, `dualBlockSubshift P` is an uncountable, infinite, uniformly
recurrent, topologically minimal, uniquely ergodic (strictly ergodic), topologically strongly
mixing, and topologically weakly mixing binary subshift whose unique shift-invariant Borel
probability measure `mu` is measure-theoretically strongly mixing, weakly mixing, totally ergodic,
non-atomic, and strictly positive on every open set meeting `dualBlockSubshift P`. -/
theorem dualBlockSubshift_strictlyErgodic_and_mixing {P : StaircaseSchedule}
    (hP : AdmissibleSchedule P) :
    IsSubshift (dualBlockSubshift P) ∧
      IsUniformlyRecurrentSubshift (dualBlockSubshift P) ∧
      IsMinimalSubshift (dualBlockSubshift P) ∧
      IsTopologicallyMixing (dualBlockSubshift P) ∧
      IsTopologicallyWeaklyMixing (dualBlockSubshift P) ∧
      ¬ (dualBlockSubshift P).Countable ∧
      (dualBlockSubshift P).Infinite ∧
      ∃ μ : MeasureTheory.Measure (ℤ → Bool),
        IsStrictlyErgodicSubshift (dualBlockSubshift P) μ ∧
        IsStronglyMixingMeasure μ ∧
        IsWeaklyMixingMeasure μ ∧
        IsTotallyErgodicMeasure μ ∧
        (∀ x : ℤ → Bool, μ {x} = 0) ∧
        ∀ U : Set (ℤ → Bool), IsOpen U → (dualBlockSubshift P ∩ U).Nonempty → 0 < μ U := by
 obtain⟨μ,ec,eb⟩:=qaO hP;have Y:=ec.2.1;have :=Y.1
 have eg:=isTopologicallyMixing_of_minimal_stronglyMixing ec.1 Y eb
 have ee: ∀ b:Bool,0 < μ (cylinder [b]):=fun b=>by
  obtain⟨x,hx,ei⟩:=yz P hP.m_le (Ya hP) (Yb hP) [b] 1 (qcW P hP.m_le (Ya hP) (Yb hP) le_rfl b)
  exact measure_pos_of_isMinimalSubshift ec.1 Y (qbQ [b]) ⟨x,hx,ei⟩
 have ed: ∀ x:ℤ → Bool,μ {x}<1:=fun x=>by
  let b:=!(x 0);have eh:Disjoint ({x}:Set (ℤ → Bool)) (cylinder [b]) :=X1.mpr (fun y hy eo=>by
    rw[XW] at hy;subst hy;have h0:=eo ⟨0,by simp⟩
    simp[b] at h0)
  have es : μ {x} + μ (cylinder [b])≤1:=by
   rw[←MeasureTheory.measure_union eh (qbQ [b]).measurableSet];exact MeasureTheory.prob_le_one
  have eu:0<(μ (cylinder [b])).toReal :=ENNReal.toReal_pos (ee b).ne' (ZW _ _)
  have et:(μ {x}).toReal+(μ (cylinder [b])).toReal≤1:=by
   have :=ENNReal.toReal_mono ENNReal.one_ne_top es
   rwa[ENNReal.toReal_add (MeasureTheory.measure_ne_top _ _) (ZW _ _),ENNReal.toReal_one] at this
  rw[←ENNReal.ofReal_toReal (ZW μ {x}),←ENNReal.ofReal_one]
  exact(ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
 have ek:=noAtoms_of_stronglyMixing Y.2.2 eb ed;have ef:¬(Xp P).Countable:=fun en=>by
  have h0 : μ (⋃ x∈Xp P,({x}:Set (ℤ → Bool)))=0 :=
   (MeasureTheory.measure_biUnion_null_iff en).mpr (fun x _=>ek x)
  rw[Set.biUnion_of_singleton] at h0;exact one_ne_zero (Y.2.1.symm.trans h0)
 have el:(Xp P).Infinite:=fun ej=>ef ej.countable
 exact⟨ec.1.1,yV hP,ec.1,eg.1,eg.2,ef,el,μ,ec,eb,isWeaklyMixing_of_isStronglyMixing eb,
  isTotallyErgodic_of_isStronglyMixing Y.2.2 eb,ek,
  fun U hU er=>measure_pos_of_isMinimalSubshift ec.1 Y hU er⟩
section
open MeasureTheory Filter Finset Set Real Function ENNReal
private inductive q4
 | coreA:q4
 | coreB:q4
 | sp:ℕ → ℕ → ℕ → q4
private def q4.isSp : q4 → Bool
 | .sp _ _ _=>true
 | _=>false
private def qaJ (P : zS) (s : ℕ) : q4 → List Bool
 | .coreA=>dualBlockA P s
 | .coreB=>dualBlockB P s
 | .sp m u v=>repeatWord u (dualBlockA P m)++repeatWord v (dualBlockB P m)
private def qc6 (P : zS) (Q : ℕ) (M : Finset ℕ) : q4 → Prop
 | .coreA=>True
 | .coreB=>True
 | .sp m u v=>m∈M∧Q≤u*blockLen P m∧Q≤v*(blockLen P m+1)
private def qaS (P : zS) (Q : ℕ) (M : Finset ℕ) (Y : List q4) : Prop :=∃ hne:Y≠[],
  (Y.head hne).isSp=false ∧
  (Y.getLast hne).isSp=false ∧
  (∀ t∈Y,qc6 P Q M t) ∧
  (∀ i:ℕ,(hi:i+1<Y.length) → (Y[i].isSp=true → Y[i+1] = .coreA) ∧
   (Y[i+1].isSp=true → Y[i] = .coreA))
private def qbb (P : zS) (Q : ℕ) (M : Finset ℕ) (Y : List q4) : Prop :=∃ hne:Y≠[],
  Y.head hne = .coreA∧Y.getLast hne = .coreA∧qaS P Q M Y
private lemma qaK {P : zS} {Q : ℕ} {M : Finset ℕ}
 {a b : List q4} (ha : qaS P Q M a) (hb : qaS P Q M b) :
 qaS P Q M (a ++ b) := by
 obtain⟨Y,et,er,eo,eg⟩:=ha;obtain⟨eb,ek,es,en,ed⟩:=hb
 have el:a++b≠[]:=List.append_ne_nil_of_left_ne_nil Y b;refine⟨el,?_,?_,fun t ht=>?_,fun i hi=>?_⟩
 · rwa[List.head_append_of_ne_nil Y]
 · rwa[List.getLast_append_of_ne_nil _ eb]
 · rcases List.mem_append.mp ht with h | h
   · exact eo t h
   · exact en t h
 · rw[List.length_append] at hi;have ej:0<a.length:=List.length_pos_of_ne_nil Y
   have ec:0<b.length:=List.length_pos_of_ne_nil eb;by_cases h1:i+1<a.length
   · rw[List.getElem_append_left (by omega),List.getElem_append_left h1];exact eg i h1
   · by_cases h2:i<a.length
     · have ei:i=a.length-1:=by omega
       have ef:a[i]'h2=a.getLast Y:=by simp[List.getLast_eq_getElem,ei]
       have ee:b[0]'ec=b.head eb:=(List.head_eq_getElem eb).symm
       rw[List.getElem_append_left h2,List.getElem_append_right (by omega)]
       have eh:i+1-a.length=0:=by omega
       simp only[eh,ef,ee,er,ek];exact⟨fun h=>Bool.noConfusion h,fun h=>Bool.noConfusion h⟩
     · rw[List.getElem_append_right (by omega),List.getElem_append_right (by omega)]
       have hs:i+1-a.length=(i-a.length)+1:=by omega
       simp only[hs];exact ed (i-a.length) (by omega)
private lemma qcj {P : zS} {Q : ℕ} {M : Finset ℕ} (s : ℕ)
 {c : List q4} (hc : qaS P Q M c) {k : ℕ} (hk : 1 ≤ k) :
 qaS P Q M (repeatWord k c) ∧ ((repeatWord k c).map (qaJ P s)).flatten =
   repeatWord k ((c.map (qaJ P s)).flatten) := by
 induction k with
 | zero=>omega
 | succ m ih =>
  cases m with
  | zero =>
   simp only[repeatWord,List.replicate_succ,List.replicate_zero,List.flatten_cons,
    List.flatten_nil,List.append_nil]
   exact⟨hc,by simp⟩
  | succ m' =>
   obtain⟨hv,Y⟩:=ih (by omega)
   rw[yh,List.map_append,List.flatten_append,Y,←yh];exact⟨qaK hc hv,rfl⟩
private lemma qcN {P : zS} {Q : ℕ} {M : Finset ℕ}
 {a b : List q4} (ha : qbb P Q M a) (hb : qbb P Q M b)
 {m u v : ℕ} (hv : qc6 P Q M (.sp m u v)) :
 qbb P Q M (a ++ [q4.sp m u v] ++ b) := by
 obtain⟨ee,et,es,_,_,_,er,eg⟩:=ha;obtain⟨ef,ej,en,_,_,_,el,ed⟩:=hb
 have ew:0<a.length:=List.length_pos_of_ne_nil ee;have ek:0<b.length:=List.length_pos_of_ne_nil ef
 have eb:a++[q4.sp m u v]≠[]:=List.append_ne_nil_of_left_ne_nil ee _
 have Y:a++[q4.sp m u v]++b≠[]:=List.append_ne_nil_of_left_ne_nil eb _
 have ei:(a++[q4.sp m u v]++b).head Y = .coreA:=by
  rw[List.head_append_of_ne_nil eb,List.head_append_of_ne_nil ee,et]
 have eh:(a++[q4.sp m u v]++b).getLast Y = .coreA:=by rw[List.getLast_append_of_ne_nil _ ef,en]
 refine⟨Y,ei,eh,Y,by rw[ei];rfl,by rw[eh];rfl,fun t ht=>?_,fun i hi=>?_⟩
 · simp only[List.append_assoc,List.mem_append,List.mem_singleton] at ht;rcases ht with h | rfl | h
   · exact er t h
   · exact hv
   · exact el t h
 · simp only[List.length_append,List.length_singleton] at hi
   have ec: ∀ r (hr:r<(a++[q4.sp m u v]++b).length),(a++[q4.sp m u v]++b)[r]'hr =
     if h1:r<a.length then a[r]'h1
     else if r=a.length then .sp m u v
     else b[r-(a.length+1)]'(by
      simp only[List.length_append,List.length_singleton] at hr;omega):=by
    intro r hr;by_cases h1:r<a.length
    · rw[dif_pos h1,List.getElem_append_left (by simp;omega),List.getElem_append_left h1]
    · rw[dif_neg h1];by_cases h2:r=a.length
      · subst h2;rw[if_pos rfl,List.getElem_append_left (by simp),Ve le_rfl];simp
      · rw[if_neg h2,List.getElem_append_right (by simp;omega)]
        simp[List.length_append]
   rw[ec i (by simp;omega),ec (i+1) (by simp;omega)]
   by_cases h1:i+1<a.length
   · rw[dif_pos (by omega),dif_pos h1];exact eg i h1
   · by_cases h2:i<a.length
     · have ev:i=a.length-1:=by omega
       rw[dif_pos h2,dif_neg h1,if_pos (by omega)]
       have eo:a[i]'h2 = .coreA:=by rw[←es,List.getLast_eq_getElem];congr
       rw[eo];exact⟨fun h=>Bool.noConfusion h,fun _=>rfl⟩
     · by_cases h3:i=a.length
       · subst h3;rw[dif_neg (by omega),if_pos rfl,dif_neg (by omega),if_neg (by omega)]
         simp only[Nat.sub_self];have eu:b[0]'ek = .coreA:=by rw[←List.head_eq_getElem ef,ej]
         rw[eu];exact⟨fun _=>rfl,fun h=>Bool.noConfusion h⟩
       · rw[dif_neg h2,if_neg h3,dif_neg (by omega),if_neg (by omega)]
         have hs:i+1-(a.length+1)=(i-(a.length+1))+1:=by omega
         simp only[hs];exact ed (i-(a.length+1)) (by omega)
private lemma qcs (P : zS) (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k)
 (n Q : ℕ) (M : Finset ℕ)
 (hQ : ∀ k ≥ n + 1, Q ≤ spacerFloor P k)
 (hM : ∀ k ≥ n + 1, P.m k ≤ n → P.m k ∈ M) :
 ∀ d : ℕ,(∃ cA : List q4, qbb P Q M cA ∧
   (cA.map (qaJ P (n + 1))).flatten = dualBlockA P (n + 1 + d)) ∧
  (∃ cB : List q4, qaS P Q M cB ∧ (cB.map (qaJ P (n + 1))).flatten = dualBlockB P (n + 1 + d)) := by
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
  cases d with
  | zero =>
   have eh:([q4.coreA]:List q4)≠[]:=List.cons_ne_nil _ _
   have eu:([q4.coreB]:List q4)≠[]:=List.cons_ne_nil _ _
   refine⟨⟨[.coreA],⟨eh,rfl,rfl,eh,rfl,rfl,by simp[qc6],by simp⟩,by
    simp[qaJ]⟩,
    ⟨[.coreB],⟨eu,rfl,rfl,by simp[qc6],by simp⟩,by simp[qaJ]⟩⟩
  | succ d' =>
   set k:=n+1+d';obtain⟨⟨cA,hcA,hevA⟩,_⟩:=ih d' (ze d')
   have el: ∀ j<P.r k,∀ acc:List q4,qbb P Q M acc → ∃ acc':List q4,qbb P Q M acc' ∧
     (acc'.map (qaJ P (n+1))).flatten =
      (acc.map (qaJ P (n+1))).flatten++spacerWord P k j++dualBlockA P k:=by
    intro j hj acc ej;have eM:=hr k;have eQ:=ha k;have eP:=hm k;by_cases eo:P.m k≤n
    · have hv:qc6 P Q M (.sp (P.m k) (2*P.a k-j) (P.a k+j)):=by
       refine⟨hM k (by omega) eo,?_,?_⟩
       · exact(hQ k (by omega)).trans (Z2 _ (by omega))
       · exact(hQ k (by omega)).trans (zd (by omega) (Yu _))
      refine⟨acc++[.sp (P.m k) (2*P.a k-j) (P.a k+j)]++cA,qcN ej hcA hv,?_⟩
      simp only[List.map_append,List.flatten_append,List.map_cons,List.map_nil,
       List.flatten_cons,List.flatten_nil,List.append_nil,qaJ,hevA,
       spacerWord,makeSpacer,k]
    · have eO:n+1≤P.m k:=by omega
      have eK:P.m k-(n+1)<d'+1:=by omega
      obtain⟨⟨dA,⟨_,_,_,hdAv⟩,hdAe⟩,⟨dB,hdBv,hdBe⟩⟩:=ih _ eK
      have eg:n+1+(P.m k-(n+1))=P.m k:=by omega
      rw[eg] at hdAe hdBe;obtain⟨eI,eH⟩:=qcj (n+1) hdAv (k:=2*P.a k-j) (by omega)
      obtain⟨eJ,eN⟩:=qcj (n+1) hdBv (k:=P.a k+j) (by omega)
      let ee:=repeatWord (2*P.a k-j) dA++repeatWord (P.a k+j) dB;have eA:qaS P Q M ee:=qaK eI eJ
      obtain⟨ec,en,_,ek⟩:=ej;obtain⟨ev,_,eC,et⟩:=hcA
      have ei:acc++ee≠[]:=List.append_ne_nil_of_left_ne_nil ec _
      refine⟨acc++ee++cA,⟨List.append_ne_nil_of_left_ne_nil ei _,
        by rw[List.head_append_of_ne_nil ei,List.head_append_of_ne_nil ec,en],
        by rw[List.getLast_append_of_ne_nil _ ev,eC],
        qaK (qaK ek eA) et⟩,?_⟩
      simp only[ee,List.map_append,List.flatten_append,eH,eN,hdAe,hdBe,hevA,
       spacerWord,makeSpacer,k]
   have eb: ∀(js:List ℕ),(∀ j∈js,j<P.r k) → ∃ c:List q4,qbb P Q M c ∧
     (c.map (qaJ P (n+1))).flatten =
      dualBlockA P k++(js.map (fun j=>spacerWord P k j++dualBlockA P k)).flatten:=by
    intro js eB
    induction js using List.reverseRecOn with
    | nil=>exact⟨cA,hcA,by simp[hevA,k]⟩
    | append_singleton xs j ihx =>
     obtain⟨cx,eL,es⟩:=ihx (fun x hx=>eB x (by simp[hx]))
     obtain⟨cy,eF,ez⟩:=el j (eB j (by simp)) cx eL
     refine⟨cy,eF,?_⟩
     simp only[ez,es,List.map_append,List.flatten_append,List.map_cons,
      List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,ZC]
   have er: ∀ js:List ℕ,
    dualBlockA P k++(js.map (fun j=>spacerWord P k j++dualBlockA P k)).flatten =
     (js.map (fun j=>dualBlockA P k++spacerWord P k j)).flatten++dualBlockA P k:=by
    intro js;induction js with
    | nil=>simp
    | cons j js ihj=>simp only[List.map_cons,List.flatten_cons,List.append_assoc,←ihj]
   have eD:n+1+(d'+1)=k+1:=by omega
   rw[eD];have eM:=hr k;obtain⟨eG,ey,ed⟩:=eb (List.range (P.r k)) (fun j hj=>YH.mp hj)
   rw[er,←yy P (hm k) (by omega)] at ed
   let ef:List ℕ:=1 :: (List.range (P.r k-1)).map (fun i=>i+1)
   obtain⟨eE,ew,Y⟩:=eb ef (fun j hj=>by
    simp only[ef,List.mem_cons,List.mem_map,List.mem_range] at hj
    rcases hj with rfl | ⟨i,hi,rfl⟩ <;> omega)
   have ex:(ef.map (fun j=>dualBlockA P k++spacerWord P k j)).flatten ++
    dualBlockA P k=dualBlockB P (k+1):=by
    rw[qa8 P (hm k)];simp only[ef,List.map_cons,List.flatten_cons,List.map_map,Function.comp_def,ZC]
   rw[er,ex] at Y;exact⟨⟨eG,ey,ed⟩,⟨eE,ew.2.2.2,Y⟩⟩
private lemma qdm {ws : List (List Bool)} {w : List Bool} {q : ℕ}
 (ei : 1 ≤ q) (eb : w.length = q) (ec : ∀ u ∈ ws, q ≤ u.length)
 (ed : w <:+: ws.flatten) :
 (∃ u ∈ ws, w <:+: u) ∨ ∃ i : ℕ, ∃ hi : i + 1 < ws.length, w <:+: ws[i] ++ ws[i + 1] := by
 induction ws with
 | nil =>
  obtain⟨i,hi,_⟩:=qg.mp ed;simp[eb] at hi;omega
 | cons u rest ih =>
  simp only[List.flatten_cons] at ed;obtain⟨i,hi,Y⟩:=qg.mp ed;rw[List.length_append,eb] at hi
  by_cases h1:i+q≤u.length
  · left;refine⟨u,List.mem_cons_self,qg.mpr ⟨i,by omega,?_⟩⟩
    rw[eb] at Y ⊢;rw[←Y,List.drop_append_of_le_length (by omega),
     YO (by rw[List.length_drop];omega)]
  · by_cases h2:u.length≤ i
    · have ee:w <:+: rest.flatten:=qg.mpr
       ⟨i-u.length,by rw[eb];omega,by
        rw[eb] at Y ⊢
        rw[←Y,List.drop_append,List.drop_eq_nil_of_le h2,List.nil_append]⟩
      rcases ih (fun v hv=>ec v (List.mem_cons_of_mem u hv)) ee with
       ⟨v,hv,ef⟩ | ⟨k,hk,eh⟩
      · exact Or.inl ⟨v,List.mem_cons_of_mem u hv,ef⟩
      · exact Or.inr ⟨k+1,Ys hk,eh⟩
    · cases rest with
      | nil=>simp at hi;omega
      | cons v tail =>
       right;refine⟨0,by simp,qg.mpr ⟨i,?_,?_⟩⟩
       · have eg:q≤v.length:=ec v (by simp)
         change i+w.length≤(u++v).length;rw[List.length_append,eb];omega
       · have eg:q≤v.length:=ec v (by simp)
         change (((u++v).drop i).take w.length)=w
         rw[eb] at Y ⊢;rw[List.flatten_cons,←List.append_assoc u v,
          YP (by rw[List.length_append];omega),
          YO (by rw[List.length_drop,List.length_append];omega)] at Y
         exact Y
private lemma qb3 (P : zS) (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k)
 {n Q q : ℕ} {M : Finset ℕ} (ew : 1 ≤ q) (eh : q ≤ Q) (es : Q ≤ blockLen P (n + 1))
 (hQ : ∀ k ≥ n + 1, Q ≤ spacerFloor P k)
 (hM : ∀ k ≥ n + 1, P.m k ≤ n → P.m k ∈ M)
 {w : List Bool} (ec : w.length = q) (hw : w ∈ subshiftLanguage (Xp P)) :
 let s := n + 1;let A:=dualBlockA P s;let B:=dualBlockB P s
 (w <:+: A++A∨w <:+: A++B∨w <:+: B++A∨w <:+: B++B) ∨
  (∃ m∈M,∃ u v:ℕ,w <:+: repeatWord u (dualBlockA P m)++repeatWord v (dualBlockB P m)) ∨
  (∃ m∈M,∃ u:ℕ,w <:+: A++repeatWord u (dualBlockA P m)) ∨
  (∃ m∈M,∃ v:ℕ,w <:+: repeatWord v (dualBlockB P m)++A):=by
 obtain⟨et,eo⟩:=(yA P hm hr ha w).mp hw;set d:=et
 have ei:w <:+: dualBlockA P (n+1+d) :=eo.trans (yr P hm (by omega))
 obtain⟨c,⟨_,_,_,hvc⟩,hev⟩:=(qcs P hm hr ha n Q M hQ hM d).1;rw[←hev] at ei;obtain⟨_,_,_,el,ev⟩:=hvc
 have eg: ∀ t∈c,q≤(qaJ P (n+1) t).length:=fun t ht=>by
  have hv:=el t ht
  cases t with
  | coreA=>exact eh.trans es
  | coreB =>
   simp only[qaJ,qE P hm hr ha (n+1)];have :=eh.trans es;omega
  | sp m u v =>
   simp only[qaJ,List.length_append,qt,qE P hm hr ha m]
   have eB:(dualBlockA P m).length=blockLen P m:=rfl;rw[eB];have :=eh.trans hv.2.1;omega
 have eu: ∀ u∈c.map (qaJ P (n+1)),q≤u.length:=by intro u hu;obtain⟨t,ht,rfl⟩:=YI.mp hu;exact eg t ht
 have ed: ∀{x y z:List Bool},q≤y.length → w <:+: x++(y++z) → w <:+: x++y∨w <:+: y++z:=by
  intro x y z hy ee;obtain⟨i,hi,eb⟩:=qg.mp ee;simp only[List.length_append,ec] at hi
  by_cases ez:i<x.length
  · left;refine qg.mpr ⟨i,by rw[List.length_append,ec];omega,?_⟩
    rw[ec] at eb ⊢;rw[←List.append_assoc x y,YP (by rw[List.length_append];omega),YO
      (by rw[List.length_drop,List.length_append];omega)] at eb
    exact eb
  · right;refine qg.mpr ⟨i-x.length,by rw[List.length_append,ec];omega,?_⟩
    rw[ec] at eb ⊢;rw[List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append] at eb
    exact eb
 have ef: ∀{x y z:List Bool},q≤y.length → w <:+: (x++y)++z → w <:+: x++y∨w <:+: y++z:=by
  intro x y z hy ee;rw[List.append_assoc] at ee;obtain⟨i,hi,eb⟩:=qg.mp ee
  simp only[List.length_append,ec] at hi;by_cases ez:i+q≤x.length+y.length
  · left;refine qg.mpr ⟨i,by rw[List.length_append,ec];omega,?_⟩
    rw[ec] at eb ⊢;rw[←List.append_assoc x y,YP (by rw[List.length_append];omega),YO
      (by rw[List.length_drop,List.length_append];omega)] at eb
    exact eb
  · right;refine qg.mpr ⟨i-x.length,by rw[List.length_append,ec];omega,?_⟩
    rw[ec] at eb ⊢;rw[List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append] at eb
    exact eb
 rcases qdm ew ec eu ei with ⟨u,hu,en⟩ | ⟨i,hi,Y⟩
 · obtain⟨t,ht,rfl⟩:=YI.mp hu
   cases t with
   | coreA=>exact Or.inl (Or.inl (List.IsInfix.trans en ⟨[],dualBlockA P (n+1),rfl⟩))
   | coreB=>exact Or.inl (Or.inr (Or.inr (Or.inr (List.IsInfix.trans en ⟨[],_,rfl⟩))))
   | sp m u v=>exact Or.inr (Or.inl ⟨m,(el _ ht).1,u,v,en⟩)
 · rw[List.length_map] at hi;simp only[List.getElem_map] at Y
   have ej:=el c[i] (List.getElem_mem (by omega))
   have ek:=el c[i+1] (List.getElem_mem hi);have er:=ev i hi
   cases hci:c[i] with
   | coreA =>
    rw[hci] at Y
    cases hci1:c[i+1] with
    | coreA=>rw[hci1] at Y;exact Or.inl (Or.inl Y)
    | coreB=>rw[hci1] at Y;exact Or.inl (Or.inr (Or.inl Y))
    | sp m u v =>
     rw[hci1] at Y ek;have eA:q≤(repeatWord u (dualBlockA P m)).length:=by
      rw[qt];exact eh.trans ek.2.1
     rcases ed eA Y with h | h
     · exact Or.inr (Or.inr (Or.inl ⟨m,ek.1,u,h⟩))
     · exact Or.inr (Or.inl ⟨m,ek.1,u,v,h⟩)
   | coreB =>
    rw[hci] at Y er
    cases hci1:c[i+1] with
    | coreA=>rw[hci1] at Y;exact Or.inl (Or.inr (Or.inr (Or.inl Y)))
    | coreB=>rw[hci1] at Y;exact Or.inl (Or.inr (Or.inr (Or.inr Y)))
    | sp m u v =>
     have :=er.2 (by simp[hci1,q4.isSp]);cases this
   | sp m u v =>
    have ex:c[i+1] = .coreA:=er.1 (by simp[hci,q4.isSp])
    rw[hci,ex] at Y;rw[hci] at ej;have ey:q≤(repeatWord v (dualBlockB P m)).length:=by
     rw[qt,qE P hm hr ha m];exact eh.trans ej.2.2
    rcases ef ey Y with h | h
    · exact Or.inr (Or.inl ⟨m,ej.1,u,v,h⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨m,ej.1,v,h⟩))
private lemma qaC {z : List Bool} (hz : 0 < z.length) {u i : ℕ} (Y : i < (repeatWord u z).length) :
 (repeatWord u z)[i]'Y = z[i % z.length]'(Vg i hz) := by
 induction u generalizing i with
 | zero=>simp[qt] at Y
 | succ u ih =>
  simp only[yh];by_cases h:i<z.length
  · rw[List.getElem_append_left h];simp[Nat.mod_eq_of_lt h]
  · have eb:i-z.length<(repeatWord u z).length:=by rw[qt] at Y ⊢;rw[Nat.succ_mul] at Y;omega
    rw[List.getElem_append_right (by omega),ih eb]
    congr 1;conv_rhs=>rw[←Z0 (not_lt.mp h),Nat.add_mod_right]
private lemma qa1 {z : List Bool} (hz : 0 < z.length) {u i q : ℕ}
 (hi : i + q ≤ u * z.length) {u' : ℕ} (eb : i % z.length + q ≤ u' * z.length) :
 ((repeatWord u z).drop i).take q = ((repeatWord u' z).drop (i % z.length)).take q := by
 refine List.ext_getElem (by simp[qt];omega) (fun t Y _=>?_)
 have ec:t<q:=by simp[qt] at Y;omega
 simp only[List.getElem_take,List.getElem_drop,qaC hz]
 congr 1;rw[Nat.add_mod (i % z.length),Nat.mod_mod,←Nat.add_mod]
private lemma qcO {z right w : List Bool} {q u u' : ℕ}
 (hz : 0 < z.length) (eb : w.length = q) (eo : q ≤ u' * z.length)
 (ee : w <:+: repeatWord u z ++ right) :
 (∃ r < z.length, w = ((repeatWord (q + 1) z).drop r).take q) ∨
  w <:+: repeatWord u' z ++ right := by
 obtain⟨i,hi,ed⟩:=qg.mp ee;rw[List.length_append,qt,eb] at hi;by_cases h1:i+q≤u*z.length
 · left;refine⟨i % z.length,Vg i hz,?_⟩
   have eh:i % z.length+q≤(q+1)*z.length:=by have :=Vg i hz;rw[Nat.add_mul,one_mul];nlinarith
   rw[←ed,eb,List.drop_append_of_le_length (by rw[qt];omega),YO (by rw[List.length_drop,qt];omega),
    qa1 hz h1 eh]
 · by_cases h2:u*z.length≤ i
   · right;refine qg.mpr ⟨u'*z.length+(i-u*z.length),by rw[List.length_append,qt,eb];omega,?_⟩
     rw[eb] at ed ⊢
     have el:u'*z.length+(i-u*z.length)-(repeatWord u' z).length =
      i-(repeatWord u z).length:=by simp only[qt];omega
     have ei:((repeatWord u' z++right).drop (u'*z.length+(i-u*z.length))) =
      right.drop (i-(repeatWord u z).length):=by
      rw[List.drop_append,List.drop_eq_nil_of_le (by rw[qt];omega),List.nil_append,el]
     have eg:((repeatWord u z++right).drop i) =
      right.drop (i-(repeatWord u z).length):=by
      rw[List.drop_append,List.drop_eq_nil_of_le (by rw[qt];omega),List.nil_append]
     rw[ei,←ed,eg]
   · right
     set k:=u*z.length-i;have hk:k<q:=by omega
     have ej:k≤u'*z.length:=by omega
     refine qg.mpr ⟨u'*z.length-k,by rw[List.length_append,qt,eb];omega,?_⟩
     have Y:(((repeatWord u' z++right).drop (u'*z.length-k)).take w.length).length =
      q:=by rw[List.length_take,List.length_drop,List.length_append,qt,eb];omega
     have ec:(((repeatWord u z++right).drop i).take w.length).length=q:=by
      rw[List.length_take,List.length_drop,List.length_append,qt,eb];omega
     refine Eq.trans ?_ ed
     refine List.ext_getElem (Y.trans ec.symm) (fun t ef _=>?_)
     have er:t<q:=by rw[Y] at ef;exact ef
     simp only[List.getElem_take,List.getElem_drop];by_cases en:t<k
     · rw[List.getElem_append_left (by rw[qt];omega),Vd (by rw[qt];omega),qaC hz,qaC hz]
       congr 1;have ek:u'*z.length-k+t+u*z.length=i+t+u'*z.length:=by omega
       rw[←Nat.add_mul_mod_self_right (u'*z.length-k+t) u z.length,ek,
        Nat.add_mul_mod_self_right (i+t) u' z.length]
     · rw[List.getElem_append_right (by rw[qt];omega),Ve (by rw[qt];omega)]
       congr 1;simp only[qt];omega
private lemma yv {z right w : List Bool} {q u u' : ℕ}
 (hz : 0 < z.length) (Y : w.length = q) (eh : q + z.length ≤ u' * z.length)
 (ec : w <:+: repeatWord u z ++ right) :
 w <:+: repeatWord u' z ++ right := by
 rcases eq_or_ne q 0 with ef | eg
 · rw[List.eq_nil_of_length_eq_zero (Y.trans ef)];exact List.nil_infix
 rcases qcO (u':=u') hz Y (by omega) ec with ⟨r,hr,ee⟩ | h
 · refine qg.mpr ⟨r,by rw[List.length_append,qt,Y];omega,?_⟩
   rw[List.drop_append_of_le_length (by rw[qt];omega),YO (by rw[List.length_drop,qt];omega),Y,ee]
   have h1:r+q≤(q+1)*z.length:=by rw[Nat.add_mul,one_mul];nlinarith
   have ed:r % z.length=r:=Nat.mod_eq_of_lt hr
   have eb:=qa1 hz (u:=q+1) (i:=r) (q:=q) h1 (u':=u') (by rw[ed];omega)
   rw[ed] at eb;exact eb.symm
 · exact h
private lemma yQ {left z w : List Bool} {q v v' : ℕ}
 (hz : 0 < z.length) (ec : w.length = q) (ed : q + z.length ≤ v' * z.length)
 (eb : w <:+: left ++ repeatWord v z) :
 w <:+: left ++ repeatWord v' z := by
 have Y: ∀ k,(repeatWord k z).reverse=repeatWord k z.reverse:=fun k=>by
  induction k with
  | zero=>rfl
  | succ k ih=>rw[yh,List.reverse_append,ih,←qaF]
 have h1:w.reverse <:+: repeatWord v z.reverse++left.reverse:=by
  rw[←Y,←List.reverse_append];exact List.reverse_infix.mpr eb
 have h2:=yv (by simpa using hz) (by simpa using ec) (by simpa using ed) h1
 rw[←Y,←List.reverse_append] at h2;simpa using List.reverse_infix.mp h2
private def qy (z : List Bool) (q : ℕ) : Finset (List Bool) :=
 (range z.length).image (fun r=>((repeatWord (q+1) z).drop r).take q)
private lemma yt {z w : List Bool} {q u : ℕ}
 (hz : 0 < z.length) (Y : w.length = q) (eb : w <:+: repeatWord u z) :
 w ∈ qy z q := by
 obtain⟨i,hi,ed⟩:=qg.mp eb;rw[qt,Y] at hi;refine XG.mpr ⟨i % z.length,Z8.mpr (Vg i hz),?_⟩
 have ec:i % z.length+q≤(q+1)*z.length:=by have :=Vg i hz;rw[Nat.add_mul,one_mul];nlinarith
 rw[←ed,Y,qa1 hz hi ec]
private def qu (x y : List Bool) (q : ℕ) : Finset (List Bool) :=
 (Finset.Ico 1 (min q (x.length+1))).image (fun k=>((x++y).drop (x.length-k)).take q)
private lemma q1 (x y : List Bool) (q : ℕ) : (qu x y q).card ≤ q := by
 refine XN.trans ?_
 rw[Nat.card_Ico];omega
private lemma yo {x y w : List Bool} {q : ℕ} (eb : w.length = q) (ec : w <:+: x ++ y) :
 w <:+: x ∨ w <:+: y ∨ w ∈ qu x y q := by
 obtain⟨i,hi,Y⟩:=qg.mp ec;rw[List.length_append,eb] at hi;by_cases h1:i+q≤x.length
 · left;refine qg.mpr ⟨i,by omega,?_⟩
   rw[eb] at Y ⊢;rw[←Y,List.drop_append_of_le_length (by omega),YO (by rw[List.length_drop];omega)]
 · by_cases h2:x.length≤ i
   · right;left;refine qg.mpr ⟨i-x.length,by omega,?_⟩
     rw[eb] at Y ⊢;rw[←Y,List.drop_append,List.drop_eq_nil_of_le h2,List.nil_append]
   · right;right;refine XG.mpr ⟨x.length-i,zw.mpr ⟨by omega,by omega⟩,?_⟩
     rw[←Y,eb,show x.length-(x.length-i)=i by omega]
private lemma qdn {xs : List (List Bool)} {w : List Bool} {q : ℕ}
 (el : 1 ≤ q) (eb : w.length = q) (Y : w <:+: xs.flatten) :
 (∃ x ∈ xs, w <:+: x) ∨ w ∈ (range (xs.length - 1)).biUnion
   (fun i => qu ((xs.take (i + 1)).flatten) ((xs.drop (i + 1)).flatten) q) := by
 induction xs with
 | nil =>
  obtain⟨_,hi,_⟩:=qg.mp Y;simp[eb] at hi;omega
 | cons x rest ih =>
  cases rest with
  | nil=>left;exact⟨x,List.mem_cons_self,by simpa using Y⟩
  | cons y tail =>
   have eg:(x :: y :: tail).flatten=x++(y :: tail).flatten:=List.flatten_cons;rw[eg] at Y
   rcases yo eb Y with hx | hr | eh
   · exact Or.inl ⟨x,List.mem_cons_self,hx⟩
   · rcases ih hr with ⟨z,hz,ei⟩ | ej
     · exact Or.inl ⟨z,List.mem_cons_of_mem x hz,ei⟩
     · right
       obtain⟨j,hj,ef⟩:=XH.mp ej;rw[Z8] at hj;by_cases ec:w∈qu x ((y :: tail).flatten) q
       · exact XH.mpr ⟨0,Z8.mpr (by simp),by simpa using ec⟩
       · refine XH.mpr ⟨j+1,Z8.mpr (by simp at hj ⊢;omega),?_⟩
         obtain⟨k,hk,ee⟩:=XG.mp ef;rw[zw] at hk
         simp only[List.take_succ_cons,List.drop_succ_cons,List.flatten_cons]
         have ed:k<((y :: tail).take (j+1)).flatten.length+1 :=ZQ hk.2 (min_le_right _ _)
         have ek:k≤(y++(List.take j tail).flatten).length:=by
          simpa[List.take_succ_cons,List.flatten_cons] using Nat.le_of_lt_succ ed
         refine XG.mpr ⟨k,zw.mpr ⟨hk.1,lt_min (ZQ hk.2 (min_le_left _ _))
           (by rw[List.length_append];omega)⟩,?_⟩
         simp only[List.take_succ_cons,List.drop_succ_cons,List.flatten_cons] at ee
         rw[←ee,List.length_append,show x.length+(y++(List.take j tail).flatten).length-k =
           x.length+((y++(List.take j tail).flatten).length-k) by omega,
          ZC x,List.drop_append,
          List.drop_eq_nil_of_le (Nat.le_add_right _ _),List.nil_append,
          Yi]
   · right
     exact XH.mpr ⟨0,Z8.mpr (by simp),by simpa using eh⟩
end

/-- **Theorem 2a (General Single-Transition Word-Complexity Upper Bound).**
For every schedule `P` with `P.m k <= k`, `2 <= P.r k`, and `P.r k <= P.a k`, every stage `n`,
threshold `Q <= blockLen P (n + 1)` with `forall  k >= n + 1, Q <= spacerFloor P k`, finite index
cover `M`
of `{P.m k | k >= n + 1 /\ P.m k <= n}`, and length `1 <= q <= Q`, the word complexity of
`dualBlockSubshift P` obeys the linear-in-`q` grammar bound below. -/
theorem dualBlockSubshift_wordComplexity_le (P : StaircaseSchedule)
    (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k)
    (n Q : ℕ) (M : Finset ℕ) (hQh : Q ≤ blockLen P (n + 1))
    (hQ : ∀ k ≥ n + 1, Q ≤ spacerFloor P k)
    (hM : ∀ k ≥ n + 1, P.m k ≤ n → P.m k ∈ M)
    {q : ℕ} (hq1 : 1 ≤ q) (hqQ : q ≤ Q) :
    wordComplexity (dualBlockSubshift P) q ≤
      (if q ≤ blockLen P n then blockLen P n else 0) +
        (2 * blockLen P (P.m n) + 1) + (6 * P.r n + 4) * q +
        ∑ m ∈ M, (3 * q + 2 * blockLen P m + 1) := by
 classical
 let s:=n+1;let As:=dualBlockA P s;let Bs:=dualBlockB P s;let An:=dualBlockA P n
 let Am:=dualBlockA P (P.m n);let Bm:=dualBlockB P (P.m n)
 let eo:Finset (List Bool) :=if q≤blockLen P n then
   (Finset.range (blockLen P n)).image (fun i=>(An.drop i).take q)
  else ∅
 let ev:Finset (List Bool) :=qy Am q∪qy Bm q
 let Y:List ℕ → List (List Bool):=fun js =>
  (js.flatMap (fun j=>[An,repeatWord (2*P.a n-j) Am,repeatWord (P.a n+j) Bm]))++[An]
 let el:List ℕ:=List.range (P.r n);let ej:List ℕ:=1 :: (List.range (P.r n-1)).map (fun i=>i+1)
 let eb:List (List Bool) → Finset (List Bool):=fun xs =>(Finset.range (xs.length-1)).biUnion
   (fun i=>qu ((xs.take (i+1)).flatten) ((xs.drop (i+1)).flatten) q)
 let eh:Finset (List Bool) :=eb (Y el)∪eb (Y ej)∪qu As As q∪qu As Bs q∪qu Bs As q∪qu Bs Bs q
 let eK:ℕ → Finset (List Bool):=fun m =>
  let u0:=dualBlockA P m;let v0:=dualBlockB P m
  qy u0 q∪qy v0 q∪qu (repeatWord (q+1) u0) (repeatWord (q+1) v0) q ∪
   qu As (repeatWord (q+1) u0) q ∪
   qu (repeatWord (q+1) v0) As q
 let ei:Finset (List Bool):=eo∪ev∪eh∪M.biUnion eK
 have en: ∀ js:List ℕ,(Y js).flatten=(js.map (fun j=>An++spacerWord P n j)).flatten++An:=by
  intro js;induction js with
  | nil=>simp[Y]
  | cons j js ih =>
   simp only[Y,List.flatMap_cons,List.append_assoc,List.flatten_cons,
    List.flatten_nil,List.append_nil,List.map_cons,List.flatten_append] at ih ⊢
   rw[ih];simp only[spacerWord,makeSpacer,Am,Bm,List.append_assoc]
 have eu: ∀ js:List ℕ,(Y js).length=3*js.length+1:=by
  intro js;induction js with
  | nil=>rfl
  | cons j js ih=>simp only[Y,List.flatMap_cons] at ih ⊢;simp at ih ⊢;omega
 have eR:(Y el).flatten=As:=by rw[en];exact(yy P (hm n) (by have :=hr n;omega)).symm
 have eQ:(Y ej).flatten=Bs:=by
  rw[en];dsimp only[Bs];rw[qa8 P (hm n)]
  simp only[ej,List.map_cons,List.flatten_cons,List.map_map,Function.comp_def,ZC,An]
 have et: ∀(js:List ℕ) {w:List Bool},w.length=q → w <:+: (Y js).flatten → w∈eo∪ev∪eb (Y js):=by
  intro js w ec eM;rcases qdn hq1 ec eM with ⟨x,hx,eJ⟩ | eX
  · simp only[Y,List.mem_append,List.mem_flatMap,List.mem_cons,List.mem_nil_iff,or_false] at hx
    have es:w <:+: An → w∈eo:=fun h=>by
     obtain⟨i,hi,e3⟩:=qg.mp h;have eL:An.length=blockLen P n:=rfl;rw[ec,eL] at hi
     have eN:q≤blockLen P n:=by omega
     simp only[eo,if_pos eN];exact XG.mpr ⟨i,Z8.mpr (by omega),by rwa[←ec]⟩
    have eB:0<Am.length:=qi P hm hr ha (P.m n);have eD:0<Bm.length:=by
     change 0<(dualBlockB P (P.m n)).length;rw[qE P hm hr ha];omega
    rcases hx with ⟨j,_,rfl | rfl | rfl⟩ | rfl
    · exact ZH _ (ZH _ (es eJ))
    · exact ZH _ (ZI _ (ZH _ (yt eB ec eJ)))
    · exact ZH _ (ZI _ (ZI _ (yt eD ec eJ)))
    · exact ZH _ (ZH _ (es eJ))
  · exact ZI _ eX
 have eO:{w:List Bool | w.length=q∧w∈subshiftLanguage (Xp P)}⊆(ei:Set (List Bool)):=by
  rintro w ⟨ec,hwL⟩;have ed:w <:+: As → w∈ei:=fun h=>by
   rw[←eR] at h;rcases Finset.mem_union.mp (et el ec h) with h1 | h2
   · exact ZH _ (ZH _ h1)
   · exact ZH _ (ZI _ (ZH _ (ZH _ (ZH _ (ZH _ (ZH _ h2))))))
  have eg:w <:+: Bs → w∈ei:=fun h=>by
   rw[←eQ] at h;rcases Finset.mem_union.mp (et ej ec h) with h1 | h2
   · exact ZH _ (ZH _ h1)
   · exact ZH _ (ZI _ (ZH _ (ZH _ (ZH _ (ZH _ (ZI _ h2))))))
  have ef:w∈eh → w∈ei:=fun h =>ZH _ (ZI _ h)
  have ee: ∀ m∈M,w∈eK m → w∈ei:=fun m ek h =>ZI _ (XH.mpr ⟨m,ek,h⟩)
  rcases qb3 P hm hr ha hq1 hqQ hQh hQ hM ec hwL with
   (h1 | h2 | h3 | h4) | ⟨m,ek,u,v,h⟩ | ⟨m,ek,u,h⟩ | ⟨m,ek,v,h⟩
  · rcases yo ec h1 with h | h | h
    · exact ed h
    · exact ed h
    · exact ef (ZH _ (ZH _ (ZH _ (ZI _ h))))
  · rcases yo ec h2 with h | h | h
    · exact ed h
    · exact eg h
    · exact ef (ZH _ (ZH _ (ZI _ h)))
  · rcases yo ec h3 with h | h | h
    · exact eg h
    · exact ed h
    · exact ef (ZH _ (ZI _ h))
  · rcases yo ec h4 with h | h | h
    · exact eg h
    · exact eg h
    · exact ef (ZI _ h)
  · have ez:0<(dualBlockA P m).length:=qi P hm hr ha m
    have eF:0<(dualBlockB P m).length:=by rw[qE P hm hr ha];omega
    have ex:q+(dualBlockA P m).length≤(q+1)*(dualBlockA P m).length:=by
     rw[Nat.add_mul,one_mul];exact Ym (Nat.le_mul_of_pos_right q (by omega)) _
    have eA:q+(dualBlockB P m).length≤(q+1)*(dualBlockB P m).length:=by
     rw[Nat.add_mul,one_mul];exact Ym (Nat.le_mul_of_pos_right q (by omega)) _
    have eV:=yQ eF ec eA (yv ez ec ex h);rcases yo ec eV with eE | ey | ew
    · exact ee m ek (ZH _ (ZH _ (ZH _ (ZH _ (yt ez ec eE)))))
    · exact ee m ek (ZH _ (ZH _ (ZH _ (ZI _ (yt eF ec ey)))))
    · exact ee m ek (ZH _ (ZH _ (ZI _ ew)))
  · have ez:0<(dualBlockA P m).length:=qi P hm hr ha m
    have ex:q+(dualBlockA P m).length≤(q+1)*(dualBlockA P m).length:=by
     rw[Nat.add_mul,one_mul];exact Ym (Nat.le_mul_of_pos_right q (by omega)) _
    rcases yo ec (yQ ez ec ex h) with
     eE | ey | ew
    · exact ed eE
    · exact ee m ek (ZH _ (ZH _ (ZH _ (ZH _ (yt ez ec ey)))))
    · exact ee m ek (ZH _ (ZI _ ew))
  · have eF:0<(dualBlockB P m).length:=by rw[qE P hm hr ha];omega
    have eA:q+(dualBlockB P m).length≤(q+1)*(dualBlockB P m).length:=by
     rw[Nat.add_mul,one_mul];exact Ym (Nat.le_mul_of_pos_right q (by omega)) _
    rcases yo ec (yv eF ec eA h) with
     eE | ey | ew
    · exact ee m ek (ZH _ (ZH _ (ZH _ (ZI _ (yt eF ec eE)))))
    · exact ed ey
    · exact ee m ek (ZI _ ew)
 have eI:Xq (Xp P) q≤ei.card:=by
  dsimp only[Xq,wordComplexity]
  simpa only[Set.ncard_coe_finset] using Set.ncard_le_ncard eO ei.finite_toSet
 have er: ∀ z:List Bool,(qy z q).card≤z.length:=fun z =>XN.trans (by rw[ZM])
 have eW:eo.card≤ if q≤blockLen P n then blockLen P n else 0:=by
  dsimp only[eo];split_ifs
  · exact XN.trans (by rw[ZM])
  · simp
 have eU:ev.card≤2*blockLen P (P.m n)+1:=by
  refine(XO _ _).trans ?_
  have h1:=er Am;have h2:=er Bm;have e4:Am.length=blockLen P (P.m n):=rfl
  have e0:Bm.length=blockLen P (P.m n)+1:=qE P hm hr ha (P.m n);omega
 have eC: ∀ js:List ℕ,js.length=P.r n → (eb (Y js)).card≤3*P.r n*q:=by
  intro js eZ;refine Finset.card_biUnion_le.trans ?_
  refine(Zb (fun i _=>q1 _ _ q)).trans ?_
  rw[Finset.sum_const,ZM,eu,eZ,Yh,smul_eq_mul]
 have eP:eh.card≤(6*P.r n+4)*q:=by
  have eH:el.length=P.r n:=List.length_range;have eG:ej.length=P.r n:=by
   have :=hr n;simp only[ej,List.length_cons,List.length_map,List.length_range];omega
  have h1:=eC el eH;have h2:=eC ej eG;have h3:=q1 As As q;have h4:=q1 As Bs q
  have h5:=q1 Bs As q;have h6:=q1 Bs Bs q;dsimp only[eh]
  have u1:=XO (eb (Y el)∪eb (Y ej)∪qu As As q∪qu As Bs q∪qu Bs As q) (qu Bs Bs q)
  have u2:=XO (eb (Y el)∪eb (Y ej)∪qu As As q∪qu As Bs q) (qu Bs As q)
  have u3:=XO (eb (Y el)∪eb (Y ej)∪qu As As q) (qu As Bs q)
  have u4:=XO (eb (Y el)∪eb (Y ej)) (qu As As q);have u5:=XO (eb (Y el)) (eb (Y ej))
  have :3*P.r n*q+3*P.r n*q+q+q+q+q=(6*P.r n+4)*q:=by ring
  omega
 have eY:(M.biUnion eK).card ≤ ∑ m∈M,(3*q+2*blockLen P m+1):=by
  refine Finset.card_biUnion_le.trans (Zb (fun m _=>?_))
  set u0:=dualBlockA P m;set v0:=dualBlockB P m;have h1:=er u0;have h2:=er v0
  have h3:=q1 (repeatWord (q+1) u0) (repeatWord (q+1) v0) q;have h4:=q1 As (repeatWord (q+1) u0) q
  have h5:=q1 (repeatWord (q+1) v0) As q;have eS:u0.length=blockLen P m:=rfl
  have eT:v0.length=blockLen P m+1:=qE P hm hr ha m
  have v1:=XO (qy u0 q∪qy v0 q∪qu (repeatWord (q+1) u0) (repeatWord (q+1) v0) q ∪
   qu As (repeatWord (q+1) u0) q) (qu (repeatWord (q+1) v0) As q)
  have v2:=XO (qy u0 q∪qy v0 q∪qu (repeatWord (q+1) u0) (repeatWord (q+1) v0) q)
   (qu As (repeatWord (q+1) u0) q)
  have v3:=XO (qy u0 q∪qy v0 q) (qu (repeatWord (q+1) u0) (repeatWord (q+1) v0) q)
  have v4:=XO (qy u0 q) (qy v0 q);rw[eS] at h1;rw[eT] at h2
  change (qy u0 q∪qy v0 q∪qu (repeatWord (q+1) u0) (repeatWord (q+1) v0) q ∪
   qu As (repeatWord (q+1) u0) q ∪
   qu (repeatWord (q+1) v0) As q).card≤_
  omega
 have w1:=XO (eo∪ev∪eh) (M.biUnion eK);have w2:=XO (eo∪ev) eh;have w3:=XO eo ev
 exact eI.trans (by dsimp only[ei] at *;omega)
section
open MeasureTheory Filter Finset Set Real Function ENNReal
private lemma qa6 (P : zS)
 (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (k : ℕ) {j : ℕ} (hj : j < P.r k) :
 dualBlockA P k ++ spacerWord P k j ++ dualBlockA P k <:+: dualBlockA P (k + 1) := by
 have Y:List.range (P.r k)=List.range j++(j :: (List.range (P.r k)).drop (j+1)):=by
  have h1:=(Vf j (List.range (P.r k))).symm;have h2:(List.range (P.r k)).take j=List.range j:=by
   rw[List.take_range,min_eq_left (YT hj)]
  have h3:(List.range (P.r k)).drop j=j :: (List.range (P.r k)).drop (j+1) :=
   (List.drop_eq_getElem_cons (by rw[List.length_range];exact hj)).trans (by simp)
  rw[h2,h3] at h1;exact h1
 rw[yy P (hm k) (by have :=hr k;omega),Y]
 simp only[List.map_append,List.flatten_append,List.map_cons,List.flatten_cons,ZC]
 cases htail:(List.range (P.r k)).drop (j+1) with
 | nil =>
  exact⟨((List.range j).map (fun i=>dualBlockA P k++spacerWord P k i)).flatten,[],by simp⟩
 | cons j' rest =>
  simp only[List.map_cons,List.flatten_cons,List.append_assoc]
  exact⟨((List.range j).map (fun i=>dualBlockA P k++spacerWord P k i)).flatten,spacerWord P k j' ++
    (rest.map (fun i=>dualBlockA P k++spacerWord P k i)).flatten++dualBlockA P k,
   by simp[List.append_assoc]⟩
end

/-- **Theorem 2b (Exact Finite-Stage Language Stabilization at Stage `2 n + 3`).**
For every schedule `P` with `P.m k = k / 2`, `2 <= P.r k`, and `P.r k <= P.a k`, whenever
`w.length <= Q <= blockLen P (n + 1)` and `forall  k >= n + 1, Q <= spacerFloor P k`, the word `w`
lies in
`subshiftLanguage (dualBlockSubshift P)` if and only if `w` is already an infix of
`dualBlockA P (2 * n + 3)`. -/
theorem dualBlockSubshift_language_eq_stage (P : StaircaseSchedule)
    (hm_half : ∀ k, P.m k = k / 2) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k)
    (n Q : ℕ) (hQh : Q ≤ blockLen P (n + 1)) (hQ : ∀ k ≥ n + 1, Q ≤ spacerFloor P k)
    (w : List Bool) (hwQ : w.length ≤ Q) :
    w ∈ subshiftLanguage (dualBlockSubshift P) ↔ w <:+: dualBlockA P (2 * n + 3) := by
 have hm: ∀ k,P.m k≤k:=fun k=>by rw[hm_half];exact Zw k 2
 refine⟨fun hw=>?_,fun eu =>(yA P hm hr ha w).mpr ⟨2*n+3,eu⟩⟩
 rcases eq_or_ne w.length 0 with eA | ev
 · rw[List.eq_nil_of_length_eq_zero eA];exact List.nil_infix
 set q:=w.length;have ex:1≤q:=Yq ev;let M:Finset ℕ:=(Finset.Icc (n+1) (2*n+1)).image P.m
 have hM: ∀ k≥n+1,P.m k≤n → P.m k∈M:=fun k hk ez =>
  XG.mpr ⟨k,X0.mpr ⟨hk,by rw[hm_half] at ez;omega⟩,rfl⟩
 set s:=n+1;set Y:=2*n+2;have ej:P.m Y=s:=by rw[hm_half];dsimp only[Y,s];omega
 have ei:2≤P.a Y:=ZP (hr Y) (ha Y)
 have ee:dualBlockA P Y++spacerWord P Y 0++dualBlockA P Y <:+:
  dualBlockA P (2*n+3) :=
  qa6 P hm hr Y (by have :=hr Y;omega)
 have eh:spacerWord P Y 0 =
  repeatWord (2*P.a Y) (dualBlockA P s)++repeatWord (P.a Y) (dualBlockB P s):=by
  simp[spacerWord,makeSpacer,ej]
 have eb:spacerWord P Y 0 <:+: dualBlockA P (2*n+3) :=
  (show spacerWord P Y 0 <:+: dualBlockA P Y++spacerWord P Y 0++dualBlockA P Y from
   ⟨dualBlockA P Y,dualBlockA P Y,by simp[List.append_assoc]⟩).trans ee
 have ef: ∀(z:List Bool) (t:ℕ),2≤t → z++z <:+: repeatWord t z:=fun z t ht=>by
  obtain⟨t',rfl⟩:=Nat.exists_eq_add_of_le ht;rw[show 2+t'=(t'+1)+1 by omega,yh,yh]
  exact⟨[],repeatWord t' z,by simp[List.append_assoc]⟩
 have ec: ∀ k∈Finset.Icc (n+1) (2*n+1),
  let m:=P.m k
  dualBlockA P s++repeatWord (2*P.a k-1) (dualBlockA P m) ++
   repeatWord (P.a k+1) (dualBlockB P m)++dualBlockA P s <:+:
   dualBlockA P (2*n+3) ∧
  q+(dualBlockA P m).length≤(2*P.a k-1)*(dualBlockA P m).length ∧
  q+(dualBlockB P m).length≤(P.a k+1)*(dualBlockB P m).length:=by
  intro k hk;obtain⟨ek,eE⟩:=X0.mp hk;obtain⟨pl,eC⟩:=qcw P hm hr (k:=s) (n:=k) ek
  obtain⟨pr,en⟩:=yZ P hm (k:=s) (n:=k) ek
  have ed:dualBlockA P s++spacerWord P k 1++dualBlockA P s <:+:
   dualBlockA P (2*n+3):=by
   have h1:dualBlockA P s++spacerWord P k 1++dualBlockA P s <:+:
    dualBlockA P k++spacerWord P k 1++dualBlockA P k :=
    ⟨pl,pr,by
     have hL:dualBlockA P k++spacerWord P k 1=pl++dualBlockA P s++spacerWord P k 1:=by rw[eC]
     rw[hL,←en];simp only[List.append_assoc]⟩
   exact h1.trans ((qa6 P hm hr k (by have :=hr k;omega)).trans (yr P hm (by omega)))
  have eD:q≤P.a k*blockLen P (P.m k):=hwQ.trans (hQ k ek);have eF:2≤P.a k:=ZP (hr k) (ha k)
  refine⟨by simpa[spacerWord,makeSpacer,List.append_assoc] using ed,?_,?_⟩
  · change q+blockLen P (P.m k)≤(2*P.a k-1)*blockLen P (P.m k);have ew:P.a k+1≤2*P.a k-1:=by omega
    have et:=Z2 (blockLen P (P.m k)) ew;rw[Nat.add_mul,one_mul] at et;omega
  · rw[qE P hm hr ha];nlinarith
 rcases qb3 P hm hr ha ex hwQ hQh hQ hM rfl hw with
  (h1 | h2 | h3 | h4) | ⟨m,eg,u,v,h⟩ | ⟨m,eg,u,h⟩ | ⟨m,eg,v,h⟩
 · refine h1.trans ((ef _ _ (by omega:2≤2*P.a Y)).trans ?_)
   rw[eh] at eb;exact List.IsInfix.trans ⟨[],_,rfl⟩ eb
 · have eB:dualBlockA P s++dualBlockB P s <:+: spacerWord P Y 0:=by
    have hA:repeatWord (2*P.a Y) (dualBlockA P s) =
     repeatWord (2*P.a Y-1) (dualBlockA P s)++dualBlockA P s:=by
     rw[←qaF,Z0 (by omega)]
    have hB:repeatWord (P.a Y) (dualBlockB P s) =
     dualBlockB P s++repeatWord (P.a Y-1) (dualBlockB P s):=by
     rw[←yh,Z0 (by omega)]
    rw[eh,hA,hB]
    exact⟨repeatWord (2*P.a Y-1) (dualBlockA P s),
     repeatWord (P.a Y-1) (dualBlockB P s),by simp only[List.append_assoc]⟩
   exact h2.trans (eB.trans eb)
 · obtain⟨pr,en⟩:=yZ P hm (k:=s) (n:=Y) (by omega)
   have ey:dualBlockB P s++dualBlockA P s <:+:
    dualBlockA P Y++spacerWord P Y 0++dualBlockA P Y:=by
    have hB:repeatWord (P.a Y) (dualBlockB P s) =
     repeatWord (P.a Y-1) (dualBlockB P s)++dualBlockB P s:=by
     rw[←qaF,Z0 (by omega)]
    have hR:dualBlockA P Y++spacerWord P Y 0++dualBlockA P Y =
     dualBlockA P Y++spacerWord P Y 0++(dualBlockA P s++pr) :=
     congrArg ((dualBlockA P Y++spacerWord P Y 0)++·) en.symm
    rw[hR,eh,hB]
    exact⟨dualBlockA P Y++repeatWord (2*P.a Y) (dualBlockA P s) ++
     repeatWord (P.a Y-1) (dualBlockB P s),pr,by simp only[List.append_assoc]⟩
   exact h3.trans (ey.trans ee)
 · refine h4.trans ((ef _ _ ei).trans ?_)
   rw[eh] at eb;exact List.IsInfix.trans ⟨_,[],List.append_nil _⟩ eb
 · obtain⟨k,hk,rfl⟩:=XG.mp eg;obtain⟨ed,eo,er⟩:=ec k hk;have el:=qi P hm hr ha (P.m k)
   have es:0<(dualBlockB P (P.m k)).length:=by rw[qE P hm hr ha];omega
   exact(yQ es rfl er (yv el rfl eo h)).trans
    (List.IsInfix.trans ⟨dualBlockA P s,dualBlockA P s,by simp[List.append_assoc]⟩ ed)
 · obtain⟨k,hk,rfl⟩:=XG.mp eg;obtain⟨ed,eo,_⟩:=ec k hk;have el:=qi P hm hr ha (P.m k)
   exact(yQ el rfl eo h).trans (List.IsInfix.trans
    ⟨[],repeatWord (P.a k+1) (dualBlockB P (P.m k))++dualBlockA P s,
     by simp only[s,List.nil_append,List.append_assoc]⟩ ed)
 · obtain⟨k,hk,rfl⟩:=XG.mp eg;obtain⟨ed,_,er⟩:=ec k hk
   have es:0<(dualBlockB P (P.m k)).length:=by rw[qE P hm hr ha];omega
   exact(yv es rfl er h).trans (List.IsInfix.trans
    ⟨dualBlockA P s++repeatWord (2*P.a k-1) (dualBlockA P (P.m k)),[],
     by simp only[s,List.append_nil,List.append_assoc]⟩ ed)
section
open MeasureTheory Filter Finset Set Real Function ENNReal
private lemma yw {n k : ℕ} : bitLen n ≤ k ↔ n < 2 ^ k := by
 have Y: ∀ m:ℕ,m<2^m:=fun m=>by
  induction m with | zero=>norm_num | succ j ih=>rw[Nat.pow_succ];omega
 constructor
 · intro ei;by_contra ee;have hn:2^k≤n:=Nat.le_of_not_lt ee
   have hsub:List.range (k+1)=(List.range (k+1)).filter (fun j=>Nat.ble (2^j) n) :=
    (List.filter_eq_self.mpr (fun j hj=>Nat.ble_eq.mpr
     ((Yy (by omega) (by have :=YH.mp hj;omega)).trans hn))).symm
   have eb:k+1≤n:=(Y k).trans_le hn
   have hsp:List.range n=List.range (k+1)++(List.range n).drop (k+1):=by
    have h:=(Vf (k+1) (List.range n)).symm;rwa[List.take_range,min_eq_left eb] at h
   have eh:k+1≤bitLen n:=by
    unfold bitLen;rw[hsp,List.filter_append,←hsub,List.length_append,List.length_range];omega
   omega
 · intro ed;rcases le_or_gt n k with eg | eb
   · exact(List.length_filter_le _ _).trans (by rw[List.length_range];exact eg)
   · have hsp:List.range n=List.range k++(List.range n).drop k:=by
      have h:=(Vf k (List.range n)).symm;rwa[List.take_range,min_eq_left eb.le] at h
     have hnil:((List.range n).drop k).filter (fun j=>Nat.ble (2^j) n)=[] :=
      List.filter_eq_nil_iff.mpr (fun j hj=>by
       obtain⟨t,ht,rfl⟩:=List.getElem_of_mem hj;simp only[List.getElem_drop,List.getElem_range]
       have ef:n<2^(k+t) :=ZQ ed (Yy (by omega) (Nat.le_add_right k t))
       exact fun ec=>not_le_of_gt ef (Nat.ble_eq.mp ec))
     unfold bitLen;rw[hsp,List.filter_append,hnil,List.append_nil]
     exact(List.length_filter_le _ _).trans (by rw[List.length_range])
private lemma qbO : Monotone bitLen := fun _ _ Y =>yw.mpr (ZR Y (yw.mp le_rfl))
private lemma qaL {n : ℕ} (hn : 1 ≤ n) :
 1 ≤ bitLen n ∧ 2 ^ (bitLen n - 1) ≤ n ∧ n < 2 ^ bitLen n := by
 have Y:0<bitLen n:=not_le.mp (fun h=>by have :=yw.mp h;omega)
 refine⟨Y,?_,yw.mp le_rfl⟩
 by_contra eb;have :=yw.mpr (Nat.lt_of_not_ge eb);omega
private lemma q8 {n k : ℕ} (Y : 2 ^ k ≤ n) (eb : n < 2 ^ (k + 1)) : bitLen n = k + 1 :=
 WB (yw.mpr eb) (zf (not_le.mp (fun h =>Wz Y (yw.mp h))))
private lemma qdy : bitLen 4 = 3 := q8 (by norm_num) (by norm_num)
private lemma qaD : bitLen 7 = 3 := q8 (by norm_num) (by norm_num)
private lemma qck {a b : ℕ} (h : a ≤ 2 * b) : bitLen a ≤ bitLen b + 1 :=yw.mpr (by
  have Y:b<2^bitLen b:=yw.mp le_rfl
  rw[Nat.pow_succ];omega)
private lemma qaE : Monotone iterLogWeight := fun a b eb => by
 have hl:bitLen (a+4)≤bitLen (b+4):=qbO (by omega)
 have Y:bitLen (bitLen (a+4)+4)≤bitLen (bitLen (b+4)+4):=qbO (by omega)
 exact zd hl (Nat.pow_le_pow_left Y 2)
private lemma qW (n : ℕ) : 27 ≤ iterLogWeight n := by
 have Y:iterLogWeight 0=27:=by simp[iterLogWeight,qdy,qaD]
 rw[←Y];exact qaE (Nat.zero_le n)
private lemma qa2 (n : ℕ) : iterLogWeight (n + 2) ≤ 4 * iterLogWeight n := by
 set Y:=bitLen (n+4);set l2:=bitLen (n+6);have ed:3≤Y:=by rw[←qdy];exact qbO (by omega)
 have ec:l2≤Y+1:=qck (by omega)
 set b0:=bitLen (Y+4);set b2:=bitLen (l2+4);have ee:3≤b0:=by rw[←qaD];exact qbO (by omega)
 have eb:b2≤b0+1:=qck (by omega)
 change l2*b2^2≤4*(Y*b0^2);have h1:l2≤2*Y:=by omega
 have h2:b2^2≤2*b0^2 :=(Nat.pow_le_pow_left eb 2).trans (by nlinarith)
 calc
  l2*b2^2≤(2*Y)*(2*b0^2):=zd h1 h2
  _ = 4*(Y*b0^2):=by ring
private lemma qcc :
 Summable (fun n : ℕ => (1 : ℝ) / (((n + 2 : ℕ) : ℝ) * (iterLogWeight n : ℝ))) := by
 have eo: ∀ M:ℕ,(∑ j∈range M,(1:ℝ)/((j+2:ℕ):ℝ)^2)≤1:=fun M=>by
  have el: ∀ M:ℕ,(∑ j∈range M,((1:ℝ)/((j+1:ℕ):ℝ)-1/((j+2:ℕ):ℝ)))=1-1/((M+1:ℕ):ℝ):=fun M=>by
   induction M with
   | zero=>simp
   | succ M ih=>rw[ZL,ih];push_cast;ring
  refine(Zb (fun j _=>?_)).trans ((el M).le.trans (sub_le_self 1 (by positivity)))
  have ek:(0:ℝ)<((j+1:ℕ):ℝ):=by positivity
  have ec:(0:ℝ)<((j+2:ℕ):ℝ):=by positivity
  rw[div_sub_div _ _ ek.ne' ec.ne',zp (sq_pos_of_pos ec) (WM ek ec)];push_cast;nlinarith
 have Y: ∀ J:ℕ,(∑ k∈range (2^(J+1)),(1:ℝ)/(((k+1:ℕ):ℝ)*((bitLen (k+5):ℝ)^2)))≤3:=fun J=>by
  have eg: ∀ J:ℕ,(∑ k∈Finset.Ico 1 (2^(J+1)),(1:ℝ)/(((k+1:ℕ):ℝ)*((bitLen (k+5):ℝ)^2))) ≤
   1 + ∑ j∈range J,(1:ℝ)/((j+2:ℕ):ℝ)^2:=fun J=>by
   induction J with
   | zero =>
    have hi:Finset.Ico 1 (2^(0+1))={1}:=by ext k;simp only[zw,z6];omega
    rw[hi,Finset.sum_singleton,Finset.sum_range_zero,add_zero]
    have eu:(1:ℝ)≤(bitLen 6:ℝ) :=by exact_mod_cast (qaL (by omega)).1
    exact div_le_one_of_le₀ (by push_cast;nlinarith) (by positivity)
   | succ J ih =>
    have eh:Finset.Ico 1 (2^(J+2))=Finset.Ico 1 (2^(J+1))∪Finset.Ico (2^(J+1)) (2^(J+2)) :=
     (Finset.Ico_union_Ico_eq_Ico (Nat.one_le_two_pow) (Yy (by omega) (by omega))).symm
    have ef:Disjoint (Finset.Ico 1 (2^(J+1))) (Finset.Ico (2^(J+1)) (2^(J+2))) :=
     X2.mpr (fun _ h1 h2=>by simp only[zw] at h1 h2;omega)
    rw[eh,X8 ef,ZL,←add_assoc];refine zv ih ?_
    have ej: ∀ k∈Finset.Ico (2^(J+1)) (2^(J+2)),(1:ℝ)/(((k+1:ℕ):ℝ)*((bitLen (k+5):ℝ)^2)) ≤
      (1:ℝ)/(((2^(J+1):ℕ):ℝ)*((J+2:ℕ):ℝ)^2):=by
     intro k hk;obtain⟨en,_⟩:=zw.mp hk
     have ed:J+2≤bitLen (k+5):=zf (not_le.mp (fun h =>Wz (by omega:2^(J+1)≤k+5) (yw.mp h)))
     refine W9 (by positivity) (mul_le_mul (by exact_mod_cast (show 2^(J+1)≤k+1 by omega))
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast ed) 2)
      (by positivity) (by positivity))
    refine(Zb ej).trans ?_
    rw[sum_const,Nat.card_Ico,nsmul_eq_mul]
    have ei:2^(J+2)-2^(J+1)=2^(J+1):=by rw[Nat.pow_succ];omega
    rw[ei];have hp:(0:ℝ)<((2^(J+1):ℕ):ℝ):=by positivity
    field_simp;exact le_rfl
  have hu:range (2^(J+1))={0}∪Finset.Ico 1 (2^(J+1)):=by
   ext k;simp only[Z8,Finset.mem_union,z6,zw];have :1≤2^(J+1):=Nat.one_le_two_pow;omega
  rw[hu,X8 (by simp)]
  have h0:(1:ℝ)/(((0+1:ℕ):ℝ)*((bitLen 5:ℝ)^2))≤1 :=div_le_one_of_le₀ (by
    have :(1:ℝ)≤(bitLen 5:ℝ):=by exact_mod_cast (qaL (by omega)).1
    push_cast;nlinarith) (by positivity)
  simp only[Finset.sum_singleton];linarith [eg J,eo J]
 refine summable_of_sum_range_le (fun _=>by positivity) (c:=5) (fun N=>?_)
 have ee: ∀ K:ℕ,(∑ n∈Finset.Ico 1 (2^(K+1)),(1:ℝ)/(((n+2:ℕ):ℝ)*(iterLogWeight n:ℝ))) ≤
  1 + ∑ k∈range K,(1:ℝ)/(((k+1:ℕ):ℝ)*((bitLen (k+5):ℝ)^2)):=by
  intro K;induction K with
  | zero =>
   have hi:Finset.Ico 1 (2^(0+1))={1}:=by ext n;simp only[zw,z6];omega
   rw[hi,Finset.sum_singleton,Finset.sum_range_zero,add_zero]
   have hg:(1:ℝ)≤((1+2:ℕ):ℝ)*(iterLogWeight 1:ℝ):=by
    have :=qW 1;exact_mod_cast (show 1≤3*iterLogWeight 1 by omega)
   exact div_le_one_of_le₀ hg (by linarith)
  | succ K ih =>
   have eh:Finset.Ico 1 (2^(K+2))=Finset.Ico 1 (2^(K+1))∪Finset.Ico (2^(K+1)) (2^(K+2)) :=
    (Finset.Ico_union_Ico_eq_Ico Nat.one_le_two_pow (Yy (by omega) (by omega))).symm
   have ef:Disjoint (Finset.Ico 1 (2^(K+1))) (Finset.Ico (2^(K+1)) (2^(K+2))) :=
    X2.mpr (fun _ h1 h2=>by simp only[zw] at h1 h2;omega)
   rw[eh,X8 ef,ZL,←add_assoc];refine zv ih ?_
   refine(Zb (g:=fun _ =>(1:ℝ)/(((2^(K+1):ℕ):ℝ) *
     (((K+1:ℕ):ℝ)*((bitLen (K+5):ℝ)^2)))) (fun n hn=>?_)).trans ?_
   · have en:=(zw.mp hn).1
     have hl:K+2≤bitLen (n+4):=zf (not_le.mp (fun h =>Wz (by omega:2^(K+1)≤n+4) (yw.mp h)))
     have ed:bitLen (K+5)≤bitLen (bitLen (n+4)+4):=qbO (by omega)
     have hφ : (K+1)*bitLen (K+5)^2≤ iterLogWeight n :=zd (by omega) (Nat.pow_le_pow_left ed 2)
     have et:0<bitLen (K+5):=(qaL (by omega)).1
     refine W9 (by positivity) (mul_le_mul (by exact_mod_cast (show 2^(K+1)≤n+2 by omega))
      (by exact_mod_cast hφ) (by positivity) (by positivity))
   · rw[sum_const,Nat.card_Ico,nsmul_eq_mul,show 2^(K+2)-2^(K+1)=2^(K+1) by rw[Nat.pow_succ];omega]
     have hp:(0:ℝ)<((2^(K+1):ℕ):ℝ):=by positivity
     field_simp;exact le_rfl
 have eb:N<2^(N+1):=ZQ (ze N)
  (by induction N with | zero=>norm_num | succ m ihm=>rw[Nat.pow_succ];omega)
 have er:(∑ n∈range N,(1:ℝ)/(((n+2:ℕ):ℝ)*(iterLogWeight n:ℝ)))≤1 + ∑ n∈Finset.Ico 1 (2^(N+1)),
   (1:ℝ)/(((n+2:ℕ):ℝ)*(iterLogWeight n:ℝ)):=by
  have h1:=sum_le_sum_of_subset_of_nonneg (range_mono eb.le)
   (f:=fun n:ℕ=>(1:ℝ)/(((n+2:ℕ):ℝ)*(iterLogWeight n:ℝ)))
   (fun _ _ _=>by positivity)
  have hu:range (2^(N+1))={0}∪Finset.Ico 1 (2^(N+1)):=by
   ext n;simp only[Z8,Finset.mem_union,z6,zw];have :1≤2^(N+1):=Nat.one_le_two_pow;omega
  rw[hu,X8 (by simp),Finset.sum_singleton] at h1
  have h0:(1:ℝ)/(((0+2:ℕ):ℝ)*(iterLogWeight 0:ℝ))≤1:=by
   have hg:(1:ℝ)≤((0+2:ℕ):ℝ)*(iterLogWeight 0:ℝ):=by
    have :=qW 0;exact_mod_cast (show 1≤2*iterLogWeight 0 by omega)
   exact div_le_one_of_le₀ hg (by linarith)
  linarith
 have es:=sum_le_sum_of_subset_of_nonneg (range_mono eb.le)
  (f:=fun k:ℕ=>(1:ℝ)/(((k+1:ℕ):ℝ)*((bitLen (k+5):ℝ)^2)))
  (fun _ _ _=>by positivity)
 linarith [ee N,Y N]
private def qs (n : ℕ) : ℕ := 2 * (n + 2) * iterLogWeight n
private lemma qQ : (∀ n, canonicalSchedule.m n ≤ n) ∧ (∀ n, 2 ≤ canonicalSchedule.r n) ∧
 (∀ n, canonicalSchedule.r n ≤ canonicalSchedule.a n) := by
 refine⟨fun n=>Zw n 2,fun n=>?_,fun n=>?_⟩
 · have :=qW (n+1);dsimp only[canonicalSchedule];nlinarith
 · cases n with
   | zero=>simp[canonicalSchedule,canonicalLenHistory]
   | succ n =>
    have Y: ∀ k,(canonicalLenHistory k).length=k+1:=fun k=>by
     induction k with
     | zero=>rfl
     | succ k ih=>simp[canonicalLenHistory,ih]
    simp only[canonicalSchedule,canonicalLenHistory,List.getD_eq_getElem?_getD]
    rw[List.getElem?_append_right (by rw[Y]),Y,Nat.sub_self]
    exact ZS _ _
private lemma qct : (∀ n, (canonicalLenHistory n).length = n + 1) ∧
 (∀ k n, k ≤ n → (canonicalLenHistory n).getD k (1, 2) = (canonicalLenHistory k).getD k (1, 2)) ∧
 (∀ n, ((canonicalLenHistory n).getD n (1, 2)).1 = blockLen canonicalSchedule n) := by
 have Y: ∀ n,(canonicalLenHistory n).length=n+1:=fun n=>by
  induction n with
  | zero=>rfl
  | succ n ih=>simp[canonicalLenHistory,ih]
 have eb: ∀ k n,k≤n → (canonicalLenHistory n).getD k (1,2) =
  (canonicalLenHistory k).getD k (1,2):=by
  intro k n ee;induction n with
  | zero=>cases Nat.eq_zero_of_le_zero ee;rfl
  | succ n ih =>
   rcases eq_or_lt_of_le ee with rfl | eg
   · rfl
   · simp only[canonicalLenHistory,List.getD_eq_getElem?_getD]
     rw[List.getElem?_append_left (by rw[Y];omega)]
     exact ih (by omega)
 obtain⟨hm,hr,ha⟩:=qQ;refine⟨Y,eb,fun n=>?_⟩
 induction n using Nat.strong_induction_on with
 | h n ih =>
  cases n with
  | zero=>rfl
  | succ m =>
   have ed:=ih m (ze m);have ec:=ih (m/2) (by omega)
   have ef:=eb (m/2) m (Zw m 2);simp only[canonicalLenHistory,List.getD_eq_getElem?_getD]
   rw[List.getElem?_append_right (by rw[Y]),Y,Nat.sub_self]
   simp only[List.getElem?_cons_zero,Option.getD_some,←List.getD_eq_getElem?_getD]
   rw[ef,ed,ec,q9 canonicalSchedule hm hr ha m]
   rfl
private lemma qdo (n : ℕ) : canonicalSchedule.a (n + 1) = max (canonicalSchedule.r (n + 1))
   (blockLen canonicalSchedule (n + 1) /
    (qs (n + 1) * (3 * blockLen canonicalSchedule ((n + 1) / 2) + 1))) := by
 obtain⟨Y,eb,ec⟩:=qct;have ed:(n+1)/2≠n+1:=by omega
 have ee:(n+1)/2≤n:=by omega
 have h1:((canonicalLenHistory (n+1)).getD (n+1) (1,2)).1 =
  blockLen canonicalSchedule (n+1):=ec (n+1)
 conv_lhs=>unfold canonicalSchedule;dsimp only;unfold canonicalLenHistory
 simp only[List.getD_eq_getElem?_getD] at h1 eb ec ⊢
 rw[List.getElem?_append_right (by rw[Y]),Y,Nat.sub_self]
 simp only[List.getElem?_cons_zero,Option.getD_some,if_neg ed];rw[eb ((n+1)/2) n ee,ec ((n+1)/2)]
 congr 2;unfold canonicalLenHistory at h1
 rw[List.getElem?_append_right (by rw[Y]),Y,Nat.sub_self] at h1
 simpa using h1
private lemma qcT (P : zS)
 (hm : ∀ k, P.m k ≤ k) (Y : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k) (n : ℕ) :
 P.r n * (P.a n * (3 * blockLen P (P.m n) + 1)) ≤ blockLen P (n + 1) := by
 rw[q9 P hm Y ha n,elevOffset];omega
private lemma qcP (n : ℕ) : 2592 ≤ canonicalSchedule.r n := by
 have :=qW (n+1);dsimp only[canonicalSchedule];nlinarith
private lemma qbX (n : ℕ) : canonicalSchedule.r (n + 1) ≤ 8 * canonicalSchedule.r n := by
 have hφ : iterLogWeight (n+2)≤4*iterLogWeight (n+1) :=(qaE (by omega)).trans (qa2 (n+1))
 have Y:n+4≤2*(n+3):=by omega
 dsimp only[canonicalSchedule]
 calc
  32*(n+4)*iterLogWeight (n+2)≤32*(2*(n+3))*(4*iterLogWeight (n+1)) :=zd (Z1 32 Y) hφ
  _ = 8*(32*(n+3)*iterLogWeight (n+1)):=by ring
private lemma qcF (n : ℕ) : qs (n + 1) ≤ 8 * qs n := by
 have hφ : iterLogWeight (n+1)≤4*iterLogWeight n :=(qaE (by omega)).trans (qa2 n)
 unfold qs
 calc
  2*(n+3)*iterLogWeight (n+1)≤2*(2*(n+2))*(4*iterLogWeight n) :=zd (Z1 2 (by omega)) hφ
  _ = 8*(2*(n+2)*iterLogWeight n):=by ring
private lemma yN (n : ℕ) : (canonicalSchedule.r n + 1) * blockLen canonicalSchedule n ≤
  blockLen canonicalSchedule (n + 1) := by
 obtain⟨hm,Y,ha⟩:=qQ;rw[q9 canonicalSchedule hm Y ha n];omega
private lemma qde {n : ℕ} (hn : 3 ≤ n) :
 canonicalSchedule.r n * (qs n * (3 * blockLen canonicalSchedule (n / 2) + 1)) ≤
  blockLen canonicalSchedule n := by
 obtain⟨hm,hr,ha⟩:=qQ;have hφ : ∀ k≤3,iterLogWeight k=27:=fun k hk=>by
  have eG:bitLen (k+4)=3:=q8 (by omega) (by omega)
  simp[iterLogWeight,eG,qaD]
 have hφ4:iterLogWeight 4=64:=by
  have ef:bitLen 8=4:=q8 (by norm_num) (by norm_num)
  simp[iterLogWeight,ef]
 have hφ5:iterLogWeight 5=64:=by
  have ef:bitLen 8=4:=q8 (by norm_num) (by norm_num)
  have eH:bitLen 9=4:=q8 (by norm_num) (by norm_num)
  simp[iterLogWeight,eH,ef]
 induction n with
 | zero=>omega
 | succ m ih =>
  by_cases ez:m=2
  · subst ez;have eb:canonicalSchedule.r 2=4320:=by simp[canonicalSchedule,hφ 3 le_rfl]
    have ee:canonicalSchedule.r 3=12288:=by simp[canonicalSchedule,hφ4]
    have ey:qs 3=270:=by simp[qs,hφ 3 le_rfl]
    have eB:4320≤canonicalSchedule.a 2:=by rw[←eb];exact ha 2
    have eJ:(3:ℕ)/2=1:=by norm_num
    have eo:canonicalSchedule.m 2=1:=by change (2:ℕ)/2=1;norm_num
    have eg: ∀(r2 r3 d3 a2 b1 b3:ℕ),r2=4320 → r3=12288 → d3=270 →
     4320≤a2 → r2*(a2*(3*b1+1))≤b3 → r3*(d3*(3*b1+1))≤b3:=by
     rintro _ _ _ a2 b1 b3 rfl rfl rfl h4 h5
     exact ZP (by omega:12288*(270*(3*b1+1))≤4320*(4320*(3*b1+1))) (ZP (Z1 4320 (Z2 _ h4)) h5)
    have ei: ∀(bl:ℕ → ℕ) (r2 r3 d3 a2 m2:ℕ),r2=4320 → r3=12288 → d3=270 → 4320≤a2 → m2=1 →
     r2*(a2*(3*bl m2+1))≤bl 3 →
     r3*(d3*(3*bl ((2+1)/2)+1))≤bl (2+1):=by
     rintro bl _ _ _ a2 _ rfl rfl rfl h4 rfl h5
     exact eg 4320 12288 270 a2 (bl 1) (bl 3) rfl rfl rfl h4 h5
    exact ei (blockLen canonicalSchedule) (canonicalSchedule.r 2)
     (canonicalSchedule.r (2+1)) (qs (2+1)) (canonicalSchedule.a 2)
     (canonicalSchedule.m 2) eb ee ey eB eo
     (qcT canonicalSchedule hm hr ha 2)
  · have eh:3≤m:=by omega
    have eA:=ih eh;by_cases eu:(m+1) % 2=1
    · have el:(m+1)/2=m/2:=by omega
      rw[el];have h1:=qbX m;have h2:=qcF m
      have h3:64≤canonicalSchedule.r m:=ZP (by norm_num) (qcP m)
      set D:=3*blockLen canonicalSchedule (m/2)+1
      calc
       canonicalSchedule.r (m+1)*(qs (m+1)*D)
         ≤ (8*canonicalSchedule.r m)*((8*qs m)*D) :=zd h1 (Z2 D h2)
       _ = 64*(canonicalSchedule.r m*(qs m*D)):=by ring
       _ ≤ canonicalSchedule.r m*blockLen canonicalSchedule m:=zd h3 eA
       _ ≤ blockLen canonicalSchedule (m+1):=by have :=yN m;nlinarith
    · set k:=(m+1)/2;have eF:m+1=2*k:=by omega
      have hp:0<blockLen canonicalSchedule k:=qi _ hm hr ha k
      have ex:3*blockLen canonicalSchedule k+1≤4*blockLen canonicalSchedule k:=by omega
      by_cases eC:k=2
      · have ew:m+1=4:=by omega
        rw[ew,eC];have eb:canonicalSchedule.r 2=4320:=by simp[canonicalSchedule,hφ 3 le_rfl]
        have ee:canonicalSchedule.r 3=12288:=by simp[canonicalSchedule,hφ4]
        have eE:canonicalSchedule.r 4=14336:=by simp[canonicalSchedule,hφ5]
        have eD:qs 4=768:=by simp[qs,hφ4]
        have eg: ∀(r2 r3 r4 d4 b2 b3 b4:ℕ),r2=4320 → r3=12288 → r4=14336 →
         d4=768 → 0<b2 → (r2+1)*b2≤b3 → (r3+1)*b3≤b4 →
         r4*(d4*(3*b2+1))≤b4:=by
         rintro _ _ _ _ b2 b3 b4 rfl rfl rfl rfl ep e5 e6
         exact ZP (by omega:14336*(768*(3*b2+1))≤12289*(4321*b2)) (ZP (Z1 12289 e5) e6)
        exact eg (canonicalSchedule.r 2) (canonicalSchedule.r 3) (canonicalSchedule.r 4)
         (qs 4) (blockLen canonicalSchedule 2) (blockLen canonicalSchedule 3)
         (blockLen canonicalSchedule 4) eb ee eE eD
         (qi canonicalSchedule hm hr ha 2) (yN 2) (yN 3)
      · have eI:3≤k:=by omega
        have ed: ∀ s t,s≤t → blockLen canonicalSchedule s≤blockLen canonicalSchedule t :=
         fun s t ev=>(qp _ hm hr ha).monotone ev
        have ek:=yN (2*k-1);have es:=yN (2*k-2);have er:=yN (2*k-3)
        have ej:blockLen canonicalSchedule k≤blockLen canonicalSchedule (2*k-3) :=
         ed k (2*k-3) (by omega)
        have en:2*k-1+1=2*k:=by omega
        have ec:canonicalSchedule.r (2*k)≤8*canonicalSchedule.r (2*k-1):=by
         rw[←en];exact qbX (2*k-1)
        have Y:qs (2*k)≤canonicalSchedule.r (2*k-2):=by
         have hφ_le:iterLogWeight (2*k)≤4*iterLogWeight (2*k-1) :=
          (qaE (show 2*k≤2*k+1 by omega)).trans
           (by have h:=qa2 (2*k-1)
               rwa[show 2*k-1+2=2*k+1 by omega] at h)
         unfold qs;dsimp only[canonicalSchedule];rw[show 2*k-2+1=2*k-1 by omega]
         have :2*(2*k+2)*4≤32*(2*k-2+3):=by omega
         calc
          2*(2*k+2)*iterLogWeight (2*k)≤2*(2*k+2)*(4*iterLogWeight (2*k-1)) :=Z1 _ hφ_le
          _ = (2*(2*k+2)*4)*iterLogWeight (2*k-1):=by ring
          _ ≤ 32*(2*k-2+3)*iterLogWeight (2*k-1) :=Z2 _ this
        have et:32≤canonicalSchedule.r (2*k-3) :=ZP (by norm_num) (qcP _)
        rw[eF];rw[show 2*k-1+1=2*k by omega] at ek
        rw[show 2*k-2+1=2*k-1 by omega] at es
        rw[show 2*k-3+1=2*k-2 by omega] at er
        calc
         canonicalSchedule.r (2*k)*(qs (2*k)*(3*blockLen canonicalSchedule k+1))
           ≤ (8*canonicalSchedule.r (2*k-1)) *
            (canonicalSchedule.r (2*k-2)*(4*blockLen canonicalSchedule k)) :=
            zd ec (zd Y ex)
         _ = canonicalSchedule.r (2*k-1)*(canonicalSchedule.r (2*k-2) *
          (32*blockLen canonicalSchedule k)):=by ring
         _ ≤ canonicalSchedule.r (2*k-1)*(canonicalSchedule.r (2*k-2) *
          ((canonicalSchedule.r (2*k-3)+1)*blockLen canonicalSchedule (2*k-3))) :=
          Z1 _ (Z1 _ (zd (by omega) ej))
         _ ≤ canonicalSchedule.r (2*k-1)*((canonicalSchedule.r (2*k-2)+1) *
           blockLen canonicalSchedule (2*k-2)) :=
          Z1 _ (ZP (Z1 _ er) (Z2 _ (Yu _)))
         _ ≤ (canonicalSchedule.r (2*k-1)+1)*blockLen canonicalSchedule (2*k-1) :=
          ZP (Z1 _ es) (Z2 _ (Yu _))
         _ ≤ blockLen canonicalSchedule (2*k):=ek
private lemma qdD {n : ℕ} (hn : 3 ≤ n) : canonicalSchedule.a n = blockLen canonicalSchedule n /
  (qs n * (3 * blockLen canonicalSchedule (n / 2) + 1)) := by
 obtain⟨m,rfl⟩:=zM (by omega:n≠0)
 rw[qdo m,max_eq_right]
 have Y:0<qs (m+1)*(3*blockLen canonicalSchedule ((m+1)/2)+1) :=
  Nat.mul_pos (by unfold qs;have :=qW (m+1);positivity) (by omega)
 exact(Nat.le_div_iff_mul_le Y).mpr (qde hn)
private lemma qaT {n : ℕ} (hn : 3 ≤ n) :
 blockLen canonicalSchedule n ≤ 8 * qs n * spacerFloor canonicalSchedule n ∧
  3 * qs n * spacerFloor canonicalSchedule n ≤ blockLen canonicalSchedule n ∧
  blockLen canonicalSchedule (n - 1) < spacerFloor canonicalSchedule n ∧
  spacerFloor canonicalSchedule n < blockLen canonicalSchedule n := by
 obtain⟨hm,hr,ha⟩:=qQ;set h:=blockLen canonicalSchedule n;set d:=blockLen canonicalSchedule (n/2)
 set D:=qs n*(3*d+1);have ef:0<d:=qi _ hm hr ha (n/2);have ee:270≤qs n:=by
  have :=qW n;unfold qs;nlinarith
 have hQ:spacerFloor canonicalSchedule n=canonicalSchedule.a n*d:=rfl
 have Y:canonicalSchedule.a n=h/D:=qdD hn;have ej:2≤canonicalSchedule.a n:=ZP (hr n) (ha n)
 have eb:canonicalSchedule.a n*D≤h:=by rw[Y];exact Nat.div_mul_le_self h D
 have ed:h<(canonicalSchedule.a n+1)*D:=by
  rw[Y];have en:=Yp h D;have ek:=Vg h (by positivity:0<D)
  rw[Nat.add_mul,one_mul,Nat.mul_comm (h/D) D];omega
 have eh:h≤8*qs n*spacerFloor canonicalSchedule n:=by
  have h1:(canonicalSchedule.a n+1)≤2*canonicalSchedule.a n:=by omega
  have h2:3*d+1≤4*d:=by omega
  have h3:(canonicalSchedule.a n+1)*D≤8*qs n*(canonicalSchedule.a n*d):=by
   calc
    (canonicalSchedule.a n+1)*(qs n*(3*d+1))
      ≤ (2*canonicalSchedule.a n)*(qs n*(4*d)) :=zd h1 (Z1 _ h2)
    _ = 8*qs n*(canonicalSchedule.a n*d):=by ring
  rw[hQ];omega
 have ei:3*qs n*spacerFloor canonicalSchedule n≤h:=by
  rw[hQ]
  calc
   3*qs n*(canonicalSchedule.a n*d)=canonicalSchedule.a n*(qs n*(3*d)):=by ring
   _ ≤ canonicalSchedule.a n*(qs n*(3*d+1)) :=Z1 _ (Z1 _ (Yu _))
   _ ≤ h:=eb
 have ec:blockLen canonicalSchedule (n-1)<spacerFloor canonicalSchedule n:=by
  have el:canonicalSchedule.r (n-1)*blockLen canonicalSchedule (n-1)≤h:=by
   have hs:=yN (n-1);rw[show n-1+1=n by omega] at hs;nlinarith
  have eg:16*qs n=canonicalSchedule.r (n-1):=by
   unfold qs;dsimp only[canonicalSchedule];rw[show n-1+3=n+2 by omega,show n-1+1=n by omega];ring
  have hp:=qi _ hm hr ha (n-1);nlinarith
 exact⟨eh,ei,ec,by nlinarith⟩
private lemma qac : StrictMono (spacerFloor canonicalSchedule) := by
 obtain⟨hm,hr,ha⟩:=qQ;refine Zq (fun n=>?_)
 by_cases Y:3≤n
 · exact lt_trans (qaT Y).2.2.2 (qaT (by omega:3≤n+1)).2.2.1
 · have hφ1:iterLogWeight 1=27:=by
    have hb:bitLen 5=3:=q8 (by norm_num) (by norm_num)
    simp[iterLogWeight,hb,qaD]
   have hφ2:iterLogWeight 2=27:=by
    have hb:bitLen 6=3:=q8 (by norm_num) (by norm_num)
    simp[iterLogWeight,hb,qaD]
   have hφ3:iterLogWeight 3=27:=by simp[iterLogWeight,qaD]
   have ef:canonicalSchedule.r 0=2592:=by simp[canonicalSchedule,hφ1]
   have ee:canonicalSchedule.r 1=3456:=by simp[canonicalSchedule,hφ2]
   have eg:canonicalSchedule.r 2=4320:=by simp[canonicalSchedule,hφ3]
   have ej:5184≤canonicalSchedule.r 3 :=show 5184≤32*(3+3)*iterLogWeight 4 by have :=qW 4;omega
   have ed:canonicalSchedule.a 0=2592:=by simp[canonicalSchedule,canonicalLenHistory,hφ1]
   have ei: ∀(P:zS) (cd:ℕ → ℕ),(∀ k,P.m k=k/2) → blockLen P 0=1 →
    P.r 0=2592 → P.r 1=3456 → P.r 2=4320 → 5184≤P.r 3 → P.a 0=2592 →
    cd 1=162 → cd 2=216 → (∀ k,P.r k≤P.a k) →
    (∀ k,P.a (k+1)=max (P.r (k+1)) (blockLen P (k+1)/(cd (k+1)*(3*blockLen P ((k+1)/2)+1)))) →
    (∀ k,P.r k*(P.a k*(3*blockLen P (P.m k)+1))≤blockLen P (k+1)) →
    (∀ k,blockLen P (k+1)=(P.r k+1)*blockLen P k+P.r k*elevOffset P k+P.r k*(P.r k-1)/2) →
    ∀ k,¬3≤k → spacerFloor P k<spacerFloor P (k+1):=by
    intro P cd em eb0 er0 er1 er2 er3 ea0 ed1 ed2 ea eas ebm ebs k hk
    have h1:2592*10368≤blockLen P 1:=by
     have h:=ebm 0;rw[em 0,show (0:ℕ)/2=0 from rfl,eb0,er0,ea0] at h;exact ZP (by norm_num) h
    have eb:P.a 1=blockLen P 1/648:=by
     have h:=eas 0;simp only[zero_add,show (1:ℕ)/2=0 from rfl,eb0,er1,ed1] at h
     rw[h,max_eq_right (by omega)]
    interval_cases k
    · simp only[spacerFloor,em,zero_add,Nat.reduceDiv,eb0,mul_one,ea0];have :=ea 1;omega
    · simp only[spacerFloor,em,Nat.reduceAdd,Nat.reduceDiv,eb0,mul_one,eb];have :=ea 2
      exact ZQ (by omega:blockLen P 1/648<4320*blockLen P 1) (Z2 _ (by omega))
    · simp only[spacerFloor,em,Nat.reduceAdd,Nat.reduceDiv];have hs:=ebs 1;unfold elevOffset at hs
      rw[show 1+1=2 from rfl,em 1,show (1:ℕ)/2=0 from rfl,eb0,er1] at hs
      have :648*P.a 1≤blockLen P 1:=by rw[eb];exact V7 _ 648
      have :3456*(3456-1)/2=5970240:=by norm_num
      have eh:blockLen P 2<216*(3*blockLen P 1+1)*4320:=by omega
      have ec:=eas 1;simp only[Nat.reduceAdd,Nat.reduceDiv,er2,ed2] at ec
      rw[ec,max_eq_left (Nat.div_lt_of_lt_mul eh).le]
      have :=ea 3;exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
   exact ei canonicalSchedule qs (fun _=>rfl) (yi canonicalSchedule)
    ef ee eg ej ed (by simp[qs,hφ1]) (by simp[qs,hφ2]) ha
    qdo (qcT canonicalSchedule hm hr ha)
    (q9 canonicalSchedule hm hr ha) n Y
private lemma qbY : zA canonicalSchedule := by
 obtain⟨hm,hr,ha⟩:=qQ
 have ef:Tendsto canonicalSchedule.m atTop atTop :=tendsto_atTop.mpr (fun M=>zl.mpr
   ⟨2*M,fun n hn=>show M≤n/2 by omega⟩)
 have ee:Tendsto canonicalSchedule.r atTop atTop :=tendsto_atTop.mpr (fun M=>zl.mpr ⟨M,fun n hn=>by
    exact ZP (by omega:M≤32*(n+3)) (Nat.le_mul_of_pos_right (32*(n+3)) (by have :=qW (n+1);omega))⟩)
 have el:Summable (fun n:ℕ =>((elevOffset canonicalSchedule n+canonicalSchedule.r n:ℕ):ℝ) /
   (blockLen canonicalSchedule n:ℝ)):=by
  refine Summable.of_norm_bounded_eventually_nat qcc (zl.mpr ⟨3,fun n hn=>?_⟩)
  rw[norm_of_nonneg (by positivity)]
  have hC:elevOffset canonicalSchedule n≤blockLen canonicalSchedule n/qs n:=by
   unfold elevOffset;rw[qdD hn];set d:=3*blockLen canonicalSchedule (n/2)+1
   rw[Nat.le_div_iff_mul_le (by unfold qs;have :=qW n;positivity)]
   calc
    blockLen canonicalSchedule n/(qs n*d)*d*qs n
      = blockLen canonicalSchedule n/(qs n*d)*(qs n*d):=by ring
    _ ≤ blockLen canonicalSchedule n:=Nat.div_mul_le_self _ _
  have hR:canonicalSchedule.r n≤blockLen canonicalSchedule n/qs n:=by
   have ed:=qde hn;have Y:0<qs n:=by unfold qs;have :=qW n;positivity
   rw[Nat.le_div_iff_mul_le Y];have :1≤3*blockLen canonicalSchedule (n/2)+1:=by omega
   calc
    canonicalSchedule.r n*qs n
      ≤ canonicalSchedule.r n*(qs n*(3*blockLen canonicalSchedule (n/2)+1)) :=
       Z1 _ (Nat.le_mul_of_pos_right _ (by omega))
    _ ≤ blockLen canonicalSchedule n:=ed
  have eh:(elevOffset canonicalSchedule n+canonicalSchedule.r n)*qs n ≤
   2*blockLen canonicalSchedule n:=by
   have h1:=Nat.div_mul_le_self (blockLen canonicalSchedule n) (qs n);nlinarith
  have ej:(0:ℝ)<(blockLen canonicalSchedule n:ℝ) :=Nat.cast_pos.mpr (qi _ hm hr ha n)
  have ei:(0:ℝ)<(((n+2:ℕ):ℝ)*(iterLogWeight n:ℝ)):=by have :=qW n;positivity
  rw[zp ej ei,one_mul]
  have en:((elevOffset canonicalSchedule n+canonicalSchedule.r n:ℕ):ℝ) *
   (2*(((n+2:ℕ):ℝ)*(iterLogWeight n:ℝ))) ≤
   2*(blockLen canonicalSchedule n:ℝ):=by
   have :(qs n:ℝ)=2*(((n+2:ℕ):ℝ)*(iterLogWeight n:ℝ)):=by unfold qs;push_cast;ring
   rw[←this];exact_mod_cast eh
  linarith
 have ec:Tendsto
  (fun n:ℕ=>((canonicalSchedule.r n:ℕ):ℝ)^2/(blockLen canonicalSchedule n:ℝ))
  atTop (nhds 0):=by
  have eg: ∀ n,128^n≤blockLen canonicalSchedule n:=fun n=>by
   induction n with
   | zero=>simp[yi]
   | succ n ih =>
    rw[Nat.pow_succ,mul_comm];exact(zd (by have :=qcP n;omega) ih).trans (yN n)
  have eb: ∀ n,canonicalSchedule.r n≤2592*8^n:=fun n=>by
   induction n with
   | zero =>
    have hb:bitLen 5=3:=q8 (by norm_num) (by norm_num)
    simp[canonicalSchedule,iterLogWeight,hb,qaD]
   | succ n ih=>have :=qbX n;rw[Nat.pow_succ];linarith
  refine YW (fun _=>by positivity) (fun n=>?_)
   (by simpa using (WW (by norm_num:(0:ℝ)≤1/2) (by norm_num:(1/2:ℝ)<1)).const_mul ((2592:ℝ)^2))
  have h1:((canonicalSchedule.r n:ℕ):ℝ)^2≤(2592:ℝ)^2*(64:ℝ)^n:=by
   have ek:((canonicalSchedule.r n:ℕ):ℝ)≤2592*(8:ℝ)^n:=by exact_mod_cast eb n
   calc
    ((canonicalSchedule.r n:ℕ):ℝ)^2≤(2592*(8:ℝ)^n)^2:=pow_le_pow_left₀ (by positivity) ek 2
    _ = (2592:ℝ)^2*((8:ℝ)^2)^n:=by rw[mul_pow,←pow_mul,mul_comm n 2,pow_mul]
    _ = (2592:ℝ)^2*(64:ℝ)^n:=by norm_num
  have h2:(128:ℝ)^n≤(blockLen canonicalSchedule n:ℝ):=by exact_mod_cast eg n
  calc
   ((canonicalSchedule.r n:ℕ):ℝ)^2/(blockLen canonicalSchedule n:ℝ)
     ≤ ((2592:ℝ)^2*(64:ℝ)^n)/(128:ℝ)^n :=div_le_div₀ (by positivity) h1 (by positivity) h2
   _ = (2592:ℝ)^2*((64:ℝ)/128)^n:=by rw[mul_div_assoc,div_pow]
   _ = (2592:ℝ)^2*((2:ℝ)^n)⁻¹:=by rw[show (64:ℝ)/128=(2:ℝ)⁻¹ by norm_num,inv_pow]
 exact⟨hm,ef,hr,ee,ha,el,ec⟩
private lemma yY : exp 1 < 272 / 100 := by
 have hb : |exp 1 - ∑ m∈range 6,(1:ℝ)^m/(m.factorial:ℝ)| < 2/1000 :=
  ZR (exp_bound (x:=(1:ℝ)) (by norm_num) (n:=6) (by omega)) (by norm_num [Nat.factorial])
 have Y:=(abs_lt.mp hb).2;simp only[ZL,Finset.sum_range_zero,Nat.factorial] at Y
 norm_num at Y;linarith
private lemma qbH : exp 1 < 3 := lt_trans yY (by norm_num)
private lemma qcd : (271 / 100 : ℝ) < exp 1 := by
 have hb : |exp 1 - ∑ m∈range 6,(1:ℝ)^m/(m.factorial:ℝ)| < 2/1000 :=
  ZR (exp_bound (x:=(1:ℝ)) (by norm_num) (n:=6) (by omega)) (by norm_num [Nat.factorial])
 have Y:=(abs_lt.mp hb).1;simp only[ZL,Finset.sum_range_zero,Nat.factorial] at Y
 norm_num at Y;linarith
private lemma yp : (69 / 100 : ℝ) < log 2 := by
 rw[←exp_lt_exp,exp_log (by norm_num)]
 have hb : |exp (69/100) - ∑ m∈range 5,(69/100:ℝ)^m/(m.factorial:ℝ)| < 2/1000 :=
  ZR (exp_bound (x:=(69/100:ℝ)) (by norm_num) (n:=5) (by omega)) (by norm_num [Nat.factorial])
 have Y:=(abs_lt.mp hb).2;simp only[ZL,Finset.sum_range_zero,Nat.factorial] at Y
 norm_num at Y;linarith
private lemma qdG : log 2 < 70 / 100 := by
 rw[←exp_lt_exp,exp_log (by norm_num)]
 have hb : |exp (70/100) - ∑ m∈range 5,(70/100:ℝ)^m/(m.factorial:ℝ)| < 3/1000 :=
  ZR (exp_bound (x:=(70/100:ℝ)) (by norm_num) (n:=5) (by omega)) (by norm_num [Nat.factorial])
 have Y:=(abs_lt.mp hb).1;simp only[ZL,Finset.sum_range_zero,Nat.factorial] at Y
 norm_num at Y;linarith
private lemma qdw : 0 < log (log (log 16)) := by
 have Y:exp 1<log 16:=by
  have h1:exp 1<272/100:=by have :=yY;linarith
  have h2:(68/100:ℝ)<log 2:=by have :=yp;linarith
  have h3:log (16:ℝ)=4*log 2:=by rw[show (16:ℝ)=(2:ℝ)^4 by norm_num,log_pow];norm_num
  linarith
 have eb:1<log (log 16):=by rw[←log_exp 1];exact log_lt_log (Wt 1) Y
 exact Xy eb
private lemma qdH {x y : ℝ} (hx : 16 ≤ x) (ec : x ≤ y) : log (log (log x)) ≤ log (log (log y)) := by
 have Y:1<log 16:=by
  have :=qcd;have he:exp 1<log 16:=by
   have h1:exp 1<272/100:=yY;have h2:(0.68:ℝ)<log 2:=lt_trans (by norm_num) yp
   have h3:log (16:ℝ)=4*log 2:=by rw[show (16:ℝ)=(2:ℝ)^4 by norm_num,log_pow];norm_num
   linarith
  linarith
 have ee:log 16≤log x:=Xz (by norm_num) hx
 have ed:log x≤log y:=Xz (by linarith) ec
 have eb:0<log (log x) :=Xy (ZQ Y ee);exact Xz eb (Xz (by linarith) ed)
private lemma qdf {m : ℕ} (hm : 4 ≤ m) : (bitLen m : ℝ) ≤ 3 * log (m : ℝ) := by
 obtain⟨h1,ec,_⟩:=qaL (by omega:1≤m)
 have eb:(2:ℝ)^(bitLen m-1)≤(m:ℝ):=by exact_mod_cast ec
 have Y:=Xz (by positivity) eb
 rw[log_pow] at Y;have ee:(69/100:ℝ)<log 2:=by have :=yp;linarith
 have ef:2*log 2≤log (m:ℝ):=by
  have :log (4:ℝ)≤log (m:ℝ) :=Xz (by norm_num) (by exact_mod_cast hm)
  have h4:log (4:ℝ)=2*log 2:=by rw[show (4:ℝ)=(2:ℝ)^2 by norm_num,log_pow];norm_num
  linarith
 have ed:((bitLen m-1:ℕ):ℝ)=(bitLen m:ℝ)-1:=by rw[Nat.cast_sub h1,Nat.cast_one]
 rw[ed] at Y;nlinarith
private lemma qc7 {n : ℕ} (hn : 21 ≤ n) :
 (iterLogWeight n : ℝ) ≤ 500 * log (n : ℝ) * (log (log (n : ℝ))) ^ 2 := by
 have eg:(21:ℝ)≤(n:ℝ):=by exact_mod_cast hn
 have Y:(3:ℝ)≤log (n:ℝ):=by
  have ef:exp 3≤(21:ℝ):=by
   rw[show (3:ℝ)=(3:ℕ)*1 by norm_num,exp_nat_mul]
   have ei:exp 1<272/100:=by have :=yY;linarith
   have ek:0<exp 1:=Wt 1;nlinarith [sq_nonneg (exp 1)]
  rw[←log_exp 3];exact Xz (Wt 3) (ef.trans eg)
 have ed:(1:ℝ)≤log (log (n:ℝ)):=by rw[←log_exp 1];exact Xz (Wt 1) (ZP (yY.le.trans (by norm_num)) Y)
 obtain⟨l,hl⟩:∃ l:ℕ,bitLen (n+4)=l:=⟨_,rfl⟩;have eb:(l:ℝ)≤4*log (n:ℝ):=by
  have h1:(l:ℝ)≤3*log ((n+4:ℕ):ℝ):=by rw[←hl];exact qdf (by omega)
  have h2:log ((n+4:ℕ):ℝ)≤(4/3:ℝ)*log (n:ℝ):=by
   have ee:=Xz (by positivity) (show ((n+4:ℕ):ℝ)≤(n:ℝ)*2 by push_cast;linarith)
   rw[log_mul (by linarith) (by norm_num)] at ee
   have :=qdG;linarith
  linarith
 obtain⟨b,hb⟩:∃ b:ℕ,bitLen (l+4)=b:=⟨_,rfl⟩;have ec:(b:ℝ)≤11*log (log (n:ℝ)):=by
  have h1:(b:ℝ)≤3*log ((l+4:ℕ):ℝ):=by rw[←hb];exact qdf (by omega)
  have h3:=Xz (by positivity) (show ((l+4:ℕ):ℝ)≤6*log (n:ℝ) by push_cast;linarith)
  rw[log_mul (by norm_num) (by linarith)] at h3
  have ej:log 6<2:=by
   rw[←log_exp 2];refine log_lt_log (by norm_num) ?_
   rw[show (2:ℝ)=(2:ℕ)*1 by norm_num,exp_nat_mul]
   have :=qcd;nlinarith
  linarith
 have hφc:(iterLogWeight n:ℝ)=(l:ℝ)*(b:ℝ)^2:=by
  change (((bitLen (n+4)*bitLen (bitLen (n+4)+4)^2:ℕ):ℝ))=_;rw[hl,hb];push_cast;rfl
 rw[hφc]
 have eh:(l:ℝ)*(b:ℝ)^2≤(4*log (n:ℝ))*(11*log (log (n:ℝ)))^2 :=
  mul_le_mul eb (pow_le_pow_left₀ (zz b) ec 2) (sq_nonneg _) (by linarith)
 nlinarith [sq_nonneg (log (log (n:ℝ)))]
private lemma qdc {n q : ℕ} (hn : 21 ≤ n) (ei : blockLen canonicalSchedule (n - 1) < q) :
 (n : ℝ) * log (n : ℝ) ≤ 9 * log (q : ℝ) := by
 obtain⟨hm,hr,ha⟩:=qQ;let P:=canonicalSchedule;have eb:(n/3)^(n/3)≤q:=by
  set t:=n/3;have ej:2*t≤n-1:=by omega
  have ee: ∀ j:ℕ,t^j≤blockLen P (t+j):=fun j=>by
   induction j with
   | zero=>simp only[pow_zero,add_zero];exact qi P hm hr ha t
   | succ j ihj =>
    have hs:=yN (t+j);have ek:t≤P.r (t+j):=by
     have hφt:1≤ iterLogWeight (t+j+1) :=ZP (by norm_num) (qW (t+j+1))
     have h1:=Z1 (32*(t+j+3)) hφt;change t≤32*(t+j+3)*iterLogWeight (t+j+1);omega
    rw[Nat.pow_succ,Nat.mul_comm];exact(zd ek ihj).trans ((Z2 _ (Yu _)).trans (yN (t+j)))
  exact(ee t).trans (((qp P hm hr ha).monotone (by omega:t+t≤n-1)).trans (ei.le))
 have eg:(n:ℝ)/4≤((n/3:ℕ):ℝ):=by
  have :n≤4*(n/3):=by omega
  have en:(n:ℝ)≤4*((n/3:ℕ):ℝ):=by exact_mod_cast this
  linarith
 have ef:sqrt (n:ℝ)≤((n/3:ℕ):ℝ):=by
  have :(n:ℝ)≤((n/3:ℕ):ℝ)^2:=by
   have :(21:ℝ)≤(n:ℝ):=by exact_mod_cast hn
   nlinarith
  exact sqrt_le_iff.mpr ⟨by positivity,this⟩
 have Y:(1/2:ℝ)*log (n:ℝ)≤log ((n/3:ℕ):ℝ):=by
  have :=Xz (Ww.mpr (by positivity)) ef
  rw[log_sqrt (by positivity)] at this;linarith
 have ed:(0:ℝ)<((n/3:ℕ):ℝ):=Nat.cast_pos.mpr (by omega)
 have ec:=Xz (pow_pos ed _) (show (((n/3:ℕ):ℝ)^(n/3))≤(q:ℝ) by exact_mod_cast eb)
 rw[log_pow] at ec;have eh:0<log (n:ℝ):=Xy (by exact_mod_cast (by omega:1<n))
 have :(1/8:ℝ)*((n:ℝ)*log (n:ℝ))≤((n/3:ℕ):ℝ)*log ((n/3:ℕ):ℝ):=by
  calc
   (1/8:ℝ)*((n:ℝ)*log (n:ℝ))=((n:ℝ)/4)*((1/2:ℝ)*log (n:ℝ)):=by ring
   _ ≤ ((n/3:ℕ):ℝ)*log ((n/3:ℕ):ℝ) :=mul_le_mul eg Y (by positivity) (by positivity)
 have el:0≤(n:ℝ)*log (n:ℝ):=by positivity
 linarith
private lemma qc8 {n q : ℕ} (hn : 21 ≤ n) (ec : blockLen canonicalSchedule (n - 1) < q) :
 log (log (n : ℝ)) ≤ log (log (log (q : ℝ))) := by
 let P:=canonicalSchedule;have ee:(1:ℝ)<log (n:ℝ):=by
  rw[←log_exp 1];refine log_lt_log (Wt 1) ?_
  exact ZQ qbH (by exact_mod_cast (show 3≤n by omega))
 have Y:(n:ℝ)≤log (q:ℝ):=by
  have h9:(9:ℝ)≤(n:ℝ):=by exact_mod_cast (show 9≤n by omega)
  have ei:(21:ℝ)≤(n:ℝ):=by exact_mod_cast hn
  have eh:(n:ℝ)≤log (q:ℝ):=by
   have eb:(2592:ℕ)^(n-1)≤q:=by
    have hg: ∀ m,2592^m≤blockLen P m:=fun m=>by
     induction m with
     | zero=>simp[yi]
     | succ m ihm =>
      rw[Nat.pow_succ,Nat.mul_comm];exact(zd (ZP (qcP m) (Yu _)) ihm).trans (yN m)
    exact(hg (n-1)).trans (ec.le)
   have hl:=Xz (by positivity) (show (2592:ℝ)^(n-1)≤(q:ℝ) by exact_mod_cast eb)
   rw[log_pow] at hl;have ef:(2:ℝ)≤log 2592:=by
    have :log 2≤log 2592:=Xz (by norm_num) (by norm_num)
    have :(2:ℝ)^11≤2592:=by norm_num
    have ed:=Xz (by positivity) this
    rw[log_pow] at ed;norm_num at ed;linarith [yp]
   have eg:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw[Nat.cast_sub (by omega:1≤n),Nat.cast_one]
   rw[eg] at hl;nlinarith
  exact eh
 exact Xz (by linarith) (Xz (by positivity) Y)
private lemma qbi {n q : ℕ} (hn : 21 ≤ n) (eb : spacerFloor canonicalSchedule n < q)
 (en : q ≤ spacerFloor canonicalSchedule (n + 1)) :
 (Xq canonicalSubshift q : ℝ) ≤ 18000000 * (q : ℝ) * log (q : ℝ) *
   (log (log (log (q : ℝ)))) ^ 2 := by
 obtain⟨hm,hr,ha⟩:=qQ;let P:=canonicalSchedule;have ev:=qaT (by omega:3≤n+1)
 have ef:=qaT (by omega:3≤n)
 have ek:1≤q:=by omega
 have eC:=dualBlockSubshift_wordComplexity_le P hm hr ha n (spacerFloor P (n+1))
  (range (n+1)) ev.2.2.2.le
  (fun k hk=>qac.monotone hk)
  (fun k _ ew=>Z8.mpr (Nat.lt_succ_of_le ew)) ek en
 have er:blockLen P (P.m n)≤blockLen P n :=(qp P hm hr ha).monotone (hm n)
 have el:(∑ m∈range (n+1),(3*q+2*blockLen P m+1))≤3*blockLen P n+6*(n+1)*q:=by
  rw[ZL];have eh:(∑ m∈range n,(3*q+2*blockLen P m+1)) ≤ ∑ _m∈range n,(6*q):=Zb (fun m ez=>by
   have eg:m≤n-1:=by have :=Z8.mp ez;omega
   have eE:blockLen P m≤blockLen P (n-1) :=(qp P hm hr ha).monotone eg
   have eF:blockLen P (n-1)<q:=lt_trans ef.2.2.1 eb;omega)
  rw[sum_const,ZM,smul_eq_mul] at eh;have hp:=qi P hm hr ha n;linarith
 have es:(if q≤blockLen P n then blockLen P n else 0)≤blockLen P n:=by split_ifs <;> omega
 have hp:=qi P hm hr ha n;have eu:blockLen P n≤8*qs n*q :=ef.1.trans (Z1 _ eb.le)
 have ee:P.r n=16*qs (n+1):=by unfold qs;dsimp only[P,canonicalSchedule];ring
 have et:P.r n≤128*qs n:=by rw[ee];linarith [qcF n]
 have ex:n+1≤qs n:=by
  unfold qs;exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by have :=qW n;omega))
 have ec:Xq canonicalSubshift q≤900*qs n*q:=by
  change wordComplexity (dualBlockSubshift P) q≤_
  have h1:Xq (Xp P) q≤7*blockLen P n+(6*P.r n+6*(n+1)+4)*q:=by nlinarith
  have h2:7*blockLen P n≤56*qs n*q:=by nlinarith
  have eD:4≤qs n:=by
   unfold qs;exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by have :=qW n;omega))
  have h3:(6*P.r n+6*(n+1)+4)*q≤844*qs n*q :=Z2 q (by omega)
  nlinarith
 have hφ_real:=qc7 hn;have ej:=qdc hn (lt_trans ef.2.2.1 eb);have ei:=qc8 hn (lt_trans ef.2.2.1 eb)
 have Y:(qs n:ℝ)≤20000*log (q:ℝ)*(log (log (log (q:ℝ))))^2:=by
  have ey:(qs n:ℝ)≤3*(n:ℝ)*(iterLogWeight n:ℝ):=by
   have eo:qs n≤3*n*iterLogWeight n:=by
    change 2*(n+2)*iterLogWeight n≤3*n*iterLogWeight n;exact Z2 _ (by omega)
   exact_mod_cast eo
  have ed:0≤log (log (n:ℝ)):=by
   refine log_nonneg ?_
   rw[←log_exp 1];refine Xz (Wt 1) ?_
   exact ZP qbH.le (by exact_mod_cast (show 3≤n by omega))
  calc
   (qs n:ℝ)≤3*(n:ℝ)*(500*log (n:ℝ)*(log (log (n:ℝ)))^2) :=ey.trans (Zo hφ_real (by positivity))
   _ = 1500*((n:ℝ)*log (n:ℝ))*(log (log (n:ℝ)))^2:=by ring
   _ ≤ 1500*(9*log (q:ℝ))*(log (log (log (q:ℝ))))^2 :=mul_le_mul (Zo ej (by norm_num))
     (pow_le_pow_left₀ ed ei 2) (sq_nonneg _)
     (YQ (by norm_num) (YQ (by norm_num) (log_nonneg (by exact_mod_cast (show 1≤q by omega)))))
   _ ≤ 20000*log (q:ℝ)*(log (log (log (q:ℝ))))^2:=by
    have eA:0≤log (q:ℝ):=log_nonneg (by exact_mod_cast ek)
    rw[show 1500*(9*log (q:ℝ))=13500*log (q:ℝ) by ring]
    exact Zp (Zp (by norm_num) eA) (sq_nonneg _)
 have eB:(Xq canonicalSubshift q:ℝ)≤900*(qs n:ℝ)*(q:ℝ):=by exact_mod_cast ec
 calc
  (Xq canonicalSubshift q:ℝ)
    ≤ 900*(20000*log (q:ℝ)*(log (log (log (q:ℝ))))^2)*(q:ℝ) :=eB.trans (Zp
      (Zo Y (by norm_num)) (zz q))
  _ = 18000000*(q:ℝ)*log (q:ℝ)*(log (log (log (q:ℝ))))^2:=by ring
private lemma yB : ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 16 ≤ q → (Xq canonicalSubshift q : ℝ) ≤
   C * (q : ℝ) * log (q : ℝ) * (log (log (log (q : ℝ)))) ^ 2 := by
 let P:=canonicalSchedule
 have eb: ∀ n≥21,∀ q:ℕ,spacerFloor P n<q → q≤spacerFloor P (n+1) → (Xq canonicalSubshift q:ℝ) ≤
   18000000*(q:ℝ)*log (q:ℝ)*(log (log (log (q:ℝ))))^2 :=
  fun n hn q h1 h2=>qbi hn h1 h2
 obtain⟨Q₂₀,hQ₂₀⟩:∃ Q₂₀:ℕ,spacerFloor P 21=Q₂₀:=⟨_,rfl⟩
 let Y:ℝ:=((2:ℝ)^Q₂₀)/((16:ℝ)*log 16*(log (log (log 16)))^2);have ek:0<log (16:ℝ):=Xy (by norm_num)
 have ef:=qdw;refine⟨max 18000000 Y,ZQ (by norm_num) (ZS _ _),fun q eh=>?_⟩
 by_cases ec:q≤Q₂₀
 · clear hQ₂₀
   have el:(Xq canonicalSubshift q:ℝ)≤(2:ℝ)^Q₂₀ :=(show (Xq canonicalSubshift q:ℝ)≤(2:ℝ)^q by
     exact_mod_cast qcg canonicalSubshift q).trans
     (WL (by norm_num) ec)
   have eg:(16:ℝ)≤(q:ℝ):=by exact_mod_cast eh
   have ed:(16:ℝ)*log 16*(log (log (log 16)))^2≤(q:ℝ)*log (q:ℝ)*(log (log (log (q:ℝ))))^2 :=
    mul_le_mul (mul_le_mul eg (Xz (by norm_num) eg) ek.le (by positivity))
     (pow_le_pow_left₀ ef.le (qdH le_rfl eg) 2) (by positivity) (by positivity)
   calc
    (Xq canonicalSubshift q:ℝ)
      ≤ Y*((16:ℝ)*log 16*(log (log (log 16)))^2):=by dsimp only[Y];rw[zs _ (by positivity)];exact el
    _ ≤ max 18000000 Y*((q:ℝ)*log (q:ℝ)*(log (log (log (q:ℝ))))^2) :=
     mul_le_mul (ZT _ _) ed (by positivity) (by positivity)
    _ = _:=by ring
 · classical
   have ei:∃ m:ℕ,q≤spacerFloor P m :=⟨q,qac.id_le q⟩;set m:=Nat.find ei
   have ee:q≤spacerFloor P m:=YF ei;have eo:21<m:=by
    by_contra et;exact ec (ee.trans ((qac.monotone (by omega)).trans hQ₂₀.le))
   have ej:spacerFloor P (m-1)<q :=not_le.mp (YG ei (by omega:m-1<m))
   have en:=eb (m-1) (by omega) q ej (by rwa[show m-1+1=m by omega])
   have eg:(16:ℝ)≤(q:ℝ):=by exact_mod_cast eh
   have er:0≤log (q:ℝ):=log_nonneg (by linarith)
   have es:0≤(q:ℝ)*log (q:ℝ)*(log (log (log (q:ℝ))))^2 :=YQ (YQ (zz q) er) (sq_nonneg _)
   exact en.trans (by
    have h1:(18000000:ℝ)≤max 18000000 Y:=ZS _ _;have h2:=es
    calc
     18000000*(q:ℝ)*log (q:ℝ)*(log (log (log (q:ℝ))))^2
       = 18000000*((q:ℝ)*log (q:ℝ)*(log (log (log (q:ℝ))))^2):=by ring
     _ ≤ max 18000000 Y*((q:ℝ)*log (q:ℝ)*(log (log (log (q:ℝ))))^2) :=Zp h1 h2
     _ = _:=by ring)
private lemma qdE {y : ℝ} (hy : 1 ≤ y) : (log y) ^ 2 ≤ 4 * y := by
 have hs:0<sqrt y:=Ww.mpr (by linarith)
 have h1:log (sqrt y)≤sqrt y :=(log_le_sub_one_of_pos hs).trans (by linarith)
 have h2:log y≤2*sqrt y:=by rw[log_sqrt (by linarith)] at h1;linarith
 have Y:0≤log y:=log_nonneg hy
 calc
  (log y)^2≤(2*sqrt y)^2:=pow_le_pow_left₀ Y h2 2
  _ = 4*y:=by rw[mul_pow,Real.sq_sqrt (by linarith)];norm_num
private lemma qbc : ¬ Summable (fun q : ℕ => (1 : ℝ) / (Xq canonicalSubshift q : ℝ)) := by
 intro eu;obtain⟨C,hC,ez⟩:=yB
 have hv:Summable (fun q:ℕ =>(1:ℝ)/((q:ℝ)*log (q:ℝ)*log (log (q:ℝ)))):=by
  have ei:=eu.mul_left (4*C)
  refine Summable.of_norm_bounded_eventually_nat ei (zl.mpr ⟨16,fun q hq=>?_⟩)
  have ek:(16:ℝ)≤(q:ℝ):=by exact_mod_cast hq
  have eD:1<log (q:ℝ):=by
   have :exp 1<log 16:=by
    have :=yY;have :=yp;have :log (16:ℝ)=4*log 2:=by
     rw[show (16:ℝ)=(2:ℝ)^4 by norm_num,log_pow];norm_num
    linarith
   have :=qcd;exact ZQ (by linarith) (Xz (by norm_num) ek)
  have er:1≤log (log (q:ℝ)):=by
   have :exp 1<log 16:=by
    have :=yY;have :=yp;have :log (16:ℝ)=4*log 2:=by
     rw[show (16:ℝ)=(2:ℝ)^4 by norm_num,log_pow];norm_num
    linarith
   rw[←log_exp 1];exact Xz (Wt 1) (ZP this.le (Xz (by norm_num) ek))
  have ev:=(qL _ qQ.1 qQ.2.1 qQ.2.2).2.1
  have eA:(0:ℝ)<(Xq canonicalSubshift q:ℝ) :=Nat.cast_pos.mpr (y7 ev q)
  rw[norm_of_nonneg (by positivity),mul_one_div,div_le_div_iff₀ (by positivity) eA,one_mul]
  have ew:=qdE er
  calc
   (Xq canonicalSubshift q:ℝ)
     ≤ C*(q:ℝ)*log (q:ℝ)*(4*log (log (q:ℝ))) :=(ez q hq).trans (Zo ew (by positivity))
   _ = 4*C*((q:ℝ)*log (q:ℝ)*log (log (q:ℝ))):=by ring
 let F:ℝ → ℝ:=fun x=>log (log (log x))
 let v:ℕ → ℝ:=fun q=>(1:ℝ)/((q:ℝ)*log (q:ℝ)*log (log (q:ℝ)))
 have ed: ∀ q≥16,F ((q+1:ℕ):ℝ)-F (q:ℝ)≤v q:=fun q hq=>by
  have ek:(16:ℝ)≤(q:ℝ):=by exact_mod_cast hq
  have et:exp 1<log 16:=by
   have :=yY;have :=yp;have :log (16:ℝ)=4*log 2:=by
    rw[show (16:ℝ)=(2:ℝ)^4 by norm_num,log_pow];norm_num
   linarith
  have ec: ∀ x≥(q:ℝ),0<x∧0<log x∧1≤log (log x) :=fun x hx=>by
    have ey:log 16≤log x:=Xz (by norm_num) (by linarith)
    have h1:0<log x:=ZQ (Wt 1) (ZQ et ey).le;have h2:1≤log (log x):=by
     rw[←log_exp 1];exact Xz (Wt 1) (by linarith)
    exact⟨by linarith,h1,h2⟩
  have eg: ∀ a b:ℝ,0<a → a≤b → log b-log a≤(b-a)/a:=by
   intro a b ha eC;have h:=log_le_sub_one_of_pos (div_pos (by linarith:0<b) ha)
   rw[log_div (by linarith) ha.ne'] at h
   have :b/a-1=(b-a)/a:=by field_simp
   linarith
  obtain⟨eo,ee,ex⟩:=ec (q:ℝ) le_rfl;have eb:(q:ℝ)≤((q+1:ℕ):ℝ):=by push_cast;linarith
  have ef:log (q:ℝ)≤log ((q+1:ℕ):ℝ):=Xz eo eb
  have eh:log (log (q:ℝ))≤log (log ((q+1:ℕ):ℝ)) :=Xz ee ef
  have s1:=eg _ _ (by linarith:0<log (log (q:ℝ))) eh
  have s2:=eg _ _ ee ef;have s3:=eg _ _ eo eb;have el:((q+1:ℕ):ℝ)-(q:ℝ)=1:=by push_cast;ring
  rw[el] at s3;dsimp only[F,v]
  calc
   log (log (log ((q+1:ℕ):ℝ)))-log (log (log (q:ℝ)))
     ≤ (log (log ((q+1:ℕ):ℝ))-log (log (q:ℝ)))/log (log (q:ℝ)):=s1
   _ ≤ ((log ((q+1:ℕ):ℝ)-log (q:ℝ))/log (q:ℝ))/log (log (q:ℝ)) :=Zn s2 (by linarith)
   _ ≤ ((1/(q:ℝ))/log (q:ℝ))/log (log (q:ℝ)) :=Zn (Zn s3 ee.le) (by linarith)
   _ = 1/((q:ℝ)*log (q:ℝ)*log (log (q:ℝ))):=by rw[div_div,div_div,mul_assoc]
 have Y:Summable (fun i:ℕ=>v (16+i)) :=hv.comp_injective (fun _ _ h=>Nat.add_left_cancel h)
 have eB: ∀ i:ℕ,0≤v (16+i):=fun i=>by
  have hs:=ed (16+i) (by omega)
  have hm:F ((16+i:ℕ):ℝ)≤F ((16+i+1:ℕ):ℝ) :=
   qdH (by exact_mod_cast (show 16≤16+i by omega)) (by push_cast;linarith)
  linarith
 have en: ∀ K:ℕ,F ((16+K:ℕ):ℝ)≤F 16 + ∑' i,v (16+i):=fun K=>by
  have h1:F ((16+K:ℕ):ℝ)-F 16 ≤ ∑ i∈range K,v (16+i):=by
   induction K with
   | zero=>simp
   | succ K ih =>
    rw[ZL];have hs:=ed (16+K) (by omega)
    rw[show 16+K+1=16+(K+1) by omega] at hs;linarith
  linarith [Y.sum_le_tsum (range K) (fun i _=>eB i)]
 have ej:Tendsto (fun K:ℕ=>F ((16+K:ℕ):ℝ))
  atTop atTop :=
  by
   have es:Tendsto (fun K:ℕ=>((16+K:ℕ):ℝ)) atTop atTop:=by
    have h1:Tendsto (fun K:ℕ=>((K+16:ℕ):ℝ))
     atTop atTop :=
     (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (Xs 16)
    simpa only[Nat.add_comm] using h1
   exact tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_log_atTop.comp es))
 obtain⟨K,hK⟩:=(ej.eventually (eventually_gt_atTop (F 16 + ∑' i,v (16+i)))).exists;linarith [en K]
private lemma y1 {ε : ℝ} (hε : 0 < ε) :
 Tendsto (fun y : ℝ => (log y) ^ 2 / y ^ ε) atTop (nhds 0) := by
 set δ : ℝ:=ε / 3;have hδ : 0 < δ:=by positivity
 have Y: ∀ y:ℝ,1≤y → 0≤(log y)^2/y^ε ∧ (log y)^2/y^ε ≤ (1 / δ^2)/y^δ:=fun y hy=>by
  have eb:0<y:=by linarith
  have h1:log (y^δ)≤y^δ :=(log_le_sub_one_of_pos (Wr eb δ)).trans (by linarith)
  rw[log_rpow eb] at h1;have h2:log y≤y^δ / δ:=(zG hδ).mpr (by linarith)
  have ec:(log y)^2≤(y^(2 * δ)) / δ^2:=by
   calc
    (log y)^2≤(y^δ / δ)^2 :=pow_le_pow_left₀ (log_nonneg hy) h2 2
    _ = (y^δ)^2 / δ^2:=div_pow _ _ 2
    _ = y^(2 * δ) / δ^2:=by rw[←Real.rpow_natCast (y^δ) 2,←rpow_mul eb.le];ring_nf
  refine⟨by positivity,?_⟩
  calc
   (log y)^2/y^ε ≤ (y^(2 * δ) / δ^2)/y^ε :=Zn ec (rpow_nonneg eb.le ε)
   _ = (1 / δ^2)*(y^(2 * δ)/y^(3 * δ)):=by
    have : ε = 3 * δ:=by dsimp only[δ];ring
    rw[this];ring
   _ = (1 / δ^2)/y^δ:=by
    rw[←rpow_sub eb,show 2 * δ - 3 * δ = -δ by ring,rpow_neg eb.le,←div_eq_mul_inv]
 refine WS ((ZU 1).mono (fun y hy=>(Y y hy).1)) ((ZU 1).mono (fun y hy=>(Y y hy).2)) ?_
 simpa using tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hδ)
private lemma qae {ε : ℝ} (hε : 0 < ε) : Tendsto (fun q : ℕ => (Xq canonicalSubshift q : ℝ) /
   ((q : ℝ) * log (q : ℝ) * (log (log (q : ℝ))) ^ ε))
  atTop (nhds 0) := by
 obtain⟨C,hC,eg⟩:=yB
 have Y:=((y1 hε).comp (tendsto_log_atTop.comp (tendsto_log_atTop.comp
   tendsto_natCast_atTop_atTop))).const_mul C
 rw[mul_zero] at Y;refine WS ((ZU 16).mono (fun q hq=>?_)) ((ZU 16).mono (fun q hq=>?_)) Y
 · have ed:(16:ℝ)≤(q:ℝ):=by exact_mod_cast hq
   have ec:1<log (q:ℝ):=ZQ
    (by have ef:(69/100:ℝ)<log 2:=by have :=yp;linarith
        have ee:log (16:ℝ)=4*log 2:=by rw[show (16:ℝ)=(2:ℝ)^4 by norm_num,log_pow];norm_num
        linarith) (Xz (by norm_num) ed)
   have eb:0<log (log (q:ℝ)):=Xy ec;positivity
 · have ed:(16:ℝ)≤(q:ℝ):=by exact_mod_cast hq
   have ec:1<log (q:ℝ):=ZQ
    (by have ef:(69/100:ℝ)<log 2:=by have :=yp;linarith
        have ee:log (16:ℝ)=4*log 2:=by rw[show (16:ℝ)=(2:ℝ)^4 by norm_num,log_pow];norm_num
        linarith) (Xz (by norm_num) ed)
   have eb:0<log (log (q:ℝ)):=Xy ec;have ei:0<(q:ℝ)*log (q:ℝ):=by positivity
   have eh:0<(log (log (q:ℝ)))^ε:=Wr eb ε;dsimp only[comp_apply]
   calc
    (Xq canonicalSubshift q:ℝ)/((q:ℝ)*log (q:ℝ)*(log (log (q:ℝ)))^ε)
      ≤ (C*(q:ℝ)*log (q:ℝ)*(log (log (log (q:ℝ))))^2)/((q:ℝ)*log (q:ℝ)*(log (log (q:ℝ)))^ε) :=
       Zn (eg q hq) (by positivity)
    _ = C*((log (log (log (q:ℝ))))^2/(log (log (q:ℝ)))^ε):=by field_simp
private lemma qbE {X : Set (ℤ → Bool)} (hX : X.Nonempty)
 (h : Tendsto (fun q : ℕ => (Xq X q : ℝ) / (q : ℝ) ^ (2 : ℝ)) atTop (nhds 0)) :
 Xi X := by
 have ef:=h.eventually (X9 one_pos)
 have Y:Tendsto (fun q:ℕ=>(2*log (q:ℝ))/(q:ℝ))
  atTop (nhds 0):=by
  have h1:=(y1 one_pos).comp tendsto_natCast_atTop_atTop;refine WS ((ZU 3).mono (fun q hq=>by
   have :(1:ℝ)<(q:ℝ):=by exact_mod_cast (show 1<q by omega)
   have :=Xy this;positivity))
   ((ZU 3).mono (fun q hq=>?_))
   (by simpa using h1.const_mul 2)
  have eb:(3:ℝ)≤(q:ℝ):=by exact_mod_cast hq
  have eg:1≤log (q:ℝ):=by rw[←log_exp 1];exact Xz (Wt 1) (ZP qbH.le eb)
  calc
   (2*log (q:ℝ))/(q:ℝ)≤(2*(log (q:ℝ))^2)/(q:ℝ) :=Zn (by nlinarith) (by positivity)
   _ = 2*((log (q:ℝ))^2/(q:ℝ)):=by ring
 refine WS
  ((ZU 1).mono (fun q hq =>YR (log_nonneg (by exact_mod_cast y7 hX q)) (zz q)))
  (((ZU 1).and ef).mono (fun q ⟨hq1,hlt⟩=>?_)) Y
 have eb:(0:ℝ)<(q:ℝ):=Nat.cast_pos.mpr hq1;have ee:(Xq X q:ℝ)≤(q:ℝ)^2:=by
  have ed:(Xq X q:ℝ)<(q:ℝ)^(2:ℝ) :=(div_lt_one (Wr eb 2)).mp hlt;exact(rpow_two (q:ℝ)▸ed).le
 have ec:=Xz (Nat.cast_pos.mpr (y7 hX q)) ee;rw[log_pow,Nat.cast_ofNat] at ec;exact Zn ec eb.le
private lemma qdp (w u : List Bool) : listInfixBool w u = true ↔ w <:+: u := by
 simp only[listInfixBool,List.any_eq_true,List.mem_range,beq_iff_eq];rw[qg];constructor
 · rintro⟨i,hi,htk⟩;have Y:w.length=((u.drop i).take w.length).length:=by rw[htk]
   rw[List.length_take,List.length_drop] at Y;exact⟨i,by omega,htk⟩
 · rintro⟨i,hi,htk⟩;exact⟨i,by omega,htk⟩
end

/-- Exact language membership characterization for `canonicalSubshift` via `canonicalDecide`. -/
theorem canonicalDecide_iff (w : List Bool) :
    w ∈ subshiftLanguage canonicalSubshift ↔ canonicalDecide w = true := by
 obtain⟨_,hr,ha⟩:=qQ;set n:=w.length+2;have hQ:=qaT (show 3≤n+1 by omega)
 have ec:w.length≤spacerFloor canonicalSchedule (n+1) :=
  ZP (by omega:w.length≤n+1) (qac.id_le (n+1))
 have eb:=dualBlockSubshift_language_eq_stage canonicalSchedule (fun _=>rfl) hr ha
  n (spacerFloor canonicalSchedule (n+1)) hQ.2.2.2.le
  (fun k hk=>qac.monotone hk) w ec
 have Y:2*n+3=2*w.length+7:=by omega
 rw[canonicalSubshift,eb,Y,canonicalDecide,qdp]
section
open MeasureTheory Filter Finset Set Real Function ENNReal
private lemma qdB : Primrec (fun k : ℕ => 2 ^ k) := by
 have h:(fun k:ℕ=>2^k)=fun k=>Nat.rec (1:ℕ) (fun _ acc=>2*acc) k:=by
  ext k;induction k with | zero=>rfl | succ k ih=>dsimp only;rw[←ih,Nat.pow_succ];ring
 rw[h];exact Primrec.nat_rec' Primrec.id (z0 1) (Xc.comp (z0 2) (Primrec.snd.comp Primrec.snd)).to₂
private lemma qc9 : Primrec bitLen := by
 unfold bitLen;have eb:Primrec₂ Nat.ble:=by
  have :Nat.ble=fun a b:ℕ=>(a-b == 0):=by
   ext a b;cases h:Nat.ble a b
   · have ee:¬a≤b:=fun ec=>by rw[Nat.ble_eq.mpr ec] at h;cases h
     symm;rw[beq_eq_false_iff_ne];omega
   · rw[Nat.ble_eq] at h;symm;rw[beq_iff_eq];omega
  rw[this];exact Primrec.beq.comp Xd (z0 0)
 have ed:(fun n:ℕ=>((List.range n).filter (fun k=>Nat.ble (2^k) n)).length) =
  fun n=>(List.range n).foldl (fun c k=>cond (Nat.ble (2^k) n) (c+1) c) 0:=by
  funext n
  have Y: ∀(l:List ℕ) (c:ℕ),l.foldl (fun a k=>cond (Nat.ble (2^k) n) (a+1) a) c =
    c+(l.filter (fun k=>Nat.ble (2^k) n)).length:=by
   intro l;induction l with
   | nil=>intro c;simp
   | cons k l ih =>
    intro c;cases hk:Nat.ble (2^k) n
    · simp only[List.foldl_cons,List.filter_cons,hk,cond_false,Bool.false_eq_true,↓reduceIte,ih]
    · simp only[List.foldl_cons,List.filter_cons,hk,cond_true,↓reduceIte,List.length_cons,ih];omega
  simpa only[zero_add] using (Y (List.range n) 0).symm
 change Primrec (fun n:ℕ=>((List.range n).filter (fun k=>Nat.ble (2^k) n)).length)
 rw[ed]
 exact Primrec.list_foldl Primrec.list_range (z0 0)
  (Primrec.cond (eb.comp (qdB.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)
   (Xb.comp (Primrec.fst.comp Primrec.snd) (z0 1))
   (Primrec.fst.comp Primrec.snd)).to₂
private lemma qbF : Primrec iterLogWeight := by
 have hl:Primrec (fun n:ℕ=>bitLen (n+4)) :=qc9.comp (Xb.comp Primrec.id (z0 4))
 have hb:Primrec (fun n:ℕ=>bitLen (bitLen (n+4)+4)) :=qc9.comp (Xb.comp hl (z0 4))
 have Y:Primrec (fun n:ℕ=>bitLen (bitLen (n+4)+4)^2):=by simpa only[sq] using Xc.comp hb hb
 exact Xc.comp hl Y
private lemma qbP {α : Type*} [Primcodable α] : Primrec (fun xs : List (List α) => xs.flatten) := by
 have Y:(fun xs:List (List α)=>xs.flatten)=fun xs=>xs.foldl (fun acc u=>acc++u) []:=by
  funext xs
  have : ∀ acc:List α,xs.foldl (fun a u=>a++u) acc=acc++xs.flatten:=by
   induction xs with
   | nil=>intro acc;simp
   | cons u xs ih=>intro acc;simp[List.foldl_cons,ih,List.append_assoc]
  simpa using (this []).symm
 rw[Y]
 exact Primrec.list_foldl Primrec.id (z0 [])
  (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
private lemma yO {α : Type*} [Primcodable α] (d : α) :
 Primrec₂ (fun (Y : List α) (i : ℕ) => Y.getD i d) := by
 have eb:(fun(Y:List α) (i:ℕ)=>Y.getD i d)=fun Y i=>(Y[i]?).getD d:=by funext Y i;exact zK
 rw[eb]
 have h1:Primrec (fun p:List α × ℕ=>(p.1[p.2]?).getD d) :=
  (Primrec.option_casesOn Primrec.list_getElem? (z0 d) Primrec.snd.to₂).of_eq
   (fun ⟨Y,i⟩=>by dsimp only;cases Y[i]? <;> rfl)
 exact h1.to₂
private lemma qcQ {α : Type*} [Primcodable α] :
 Primrec₂ (fun (k : ℕ) (w : List α) => List.replicate k w) := by
 have h:Primrec (fun p:ℕ × List α=>List.replicate p.1 p.2) :=(Primrec.nat_rec' Primrec.fst (z0 [])
   (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
   (fun ⟨k,_⟩=>by
    induction k with
    | zero=>rfl
    | succ k ih=>dsimp only at ih ⊢;rw[ih];rfl)
 exact h.to₂
private lemma qce : Primrec₂ (repeatWord (α := Bool)) :=qbP.comp qcQ
private lemma qbZ : Primrec canonicalSchedule.r := by
 have h1:Primrec (fun n:ℕ=>32*(n+3)) :=Xc.comp (z0 32) (Xb.comp Primrec.id (z0 3))
 have Y:Primrec (fun n:ℕ=>iterLogWeight (n+1)) :=qbF.comp (Xb.comp Primrec.id (z0 1))
 exact Xc.comp h1 Y
private lemma qdC : Primrec₂ (fun a b : ℕ => max a b) := by
 have :(fun a b:ℕ=>max a b)=fun a b=>a+(b-a):=by ext a b;omega
 rw[this];exact Xb.comp Primrec.fst (Xd.comp Primrec.snd Primrec.fst)
private lemma qb6 : Primrec canonicalLenHistory := by
 let eb:ℕ × List (ℕ × ℕ) → List (ℕ × ℕ):=fun p =>
  let n:=p.1;let Y:=p.2;let ej:=Y.getD n (1,2);let hn:=ej.1;let an:=ej.2
  let rn:=canonicalSchedule.r n;let dn:=(Y.getD (n/2) (1,2)).1
  let eh:=(rn+1)*hn+rn*(an*(3*dn+1))+rn*(rn-1)/2
  let ex:=if (n+1)/2=n+1 then eh else (Y.getD ((n+1)/2) (1,2)).1;let ek:=2*(n+3)*iterLogWeight (n+1)
  let er:=canonicalSchedule.r (n+1);let ew:=max er (eh/(ek*(3*ex+1)))
  Y++[(eh,ew)]
 have ef:Primrec eb:=by
  have pn:Primrec (fun p:ℕ × List (ℕ × ℕ)=>p.1):=Primrec.fst
  have pp:Primrec (fun p:ℕ × List (ℕ × ℕ)=>p.2):=Primrec.snd
  have ed:=(yO ((1,2):ℕ × ℕ)).comp pp pn;have eu:=Primrec.fst.comp ed;have ey:=Primrec.snd.comp ed
  have ec:=qbZ.comp pn
  have eA:=Primrec.fst.comp ((yO ((1,2):ℕ × ℕ)).comp pp (Primrec.nat_div.comp pn (z0 2)))
  have ez:=Xc.comp (Xb.comp ec (z0 1)) eu
  have es:=Xc.comp ec (Xc.comp ey (Xb.comp (Xc.comp (z0 3) eA) (z0 1)))
  have ev:=Primrec.nat_div.comp (Xc.comp ec (Xd.comp ec (z0 1))) (z0 2)
  have ee:=Xb.comp (Xb.comp ez es) ev;have eg:=Xb.comp pn (z0 1)
  have en:Primrec (fun p:ℕ × List (ℕ × ℕ) =>if (p.1+1)/2=p.1+1 then
    ((canonicalSchedule.r p.1+1)*(p.2.getD p.1 (1,2)).1 +
     canonicalSchedule.r p.1*((p.2.getD p.1 (1,2)).2*(3*(p.2.getD (p.1/2) (1,2)).1+1)) +
     canonicalSchedule.r p.1*(canonicalSchedule.r p.1-1)/2)
   else (p.2.getD ((p.1+1)/2) (1,2)).1):=by
   have : ∀ p:ℕ × List (ℕ × ℕ),¬((p.1+1)/2=p.1+1):=fun p=>by omega
   simp only[this,if_false]
   exact Primrec.fst.comp ((yO ((1,2):ℕ × ℕ)).comp pp (Primrec.nat_div.comp eg (z0 2)))
  have ei:=Xc.comp
   (Xc.comp (z0 2) (Xb.comp pn (z0 3)))
   (qbF.comp eg)
  have eo:=qbZ.comp eg
  have el:=qdC.comp eo (Primrec.nat_div.comp ee (Xc.comp ei (Xb.comp (Xc.comp (z0 3) en) (z0 1))))
  exact Primrec.list_append.comp pp (Primrec.list_cons.comp (Xe ee el) (z0 []))
 have et:canonicalLenHistory=fun n =>Nat.rec [(1,32*3*iterLogWeight 1)] (fun k Y=>eb (k,Y)) n:=by
  funext n;induction n with
  | zero=>rfl
  | succ k ih=>simp only[canonicalLenHistory,eb,ih];rfl
 rw[et];exact Primrec.nat_rec' Primrec.id (z0 _) (ef.comp Primrec.snd).to₂
private lemma qcu : Primrec (dualBlockA canonicalSchedule) := by
 have pa:Primrec canonicalSchedule.a :=Primrec.snd.comp ((yO ((1,2):ℕ × ℕ)).comp qb6 Primrec.id)
 have pm:Primrec canonicalSchedule.m:=Primrec.nat_div.comp Primrec.id (z0 2)
 have ec:Primrec (fun p:(List Bool × List Bool) × (ℕ × ℕ) =>makeSpacer p.1.1 p.1.2 p.2.1 p.2.2):=by
  let Q:=(List Bool × List Bool) × (ℕ × ℕ)
  have pu:Primrec (fun p:Q=>p.1.1):=Primrec.fst.comp Primrec.fst
  have pv:Primrec (fun p:Q=>p.1.2):=Primrec.snd.comp Primrec.fst
  have el:Primrec (fun p:Q=>p.2.1):=Primrec.fst.comp Primrec.snd
  have pj:Primrec (fun p:Q=>p.2.2):=Primrec.snd.comp Primrec.snd
  exact Primrec.list_append.comp
   (qce.comp (Xd.comp (Xc.comp (z0 2) el) pj) pu)
   (qce.comp (Xb.comp el pj) pv)
 let Y:List Bool × List Bool:=([false],[false,true])
 let ed:ℕ × List (List Bool × List Bool) → List (List Bool × List Bool):=fun q =>
  let n:=q.1;let eb:=q.2;let eo:=eb.getD n Y;let sp:=eb.getD (canonicalSchedule.m n) Y
  eb++[assembleDualStep eo.1 sp.1 sp.2 (canonicalSchedule.r n) (canonicalSchedule.a n)]
 have eh:Primrec ed:=by
  have pn:Primrec (fun q:ℕ × List (List Bool × List Bool)=>q.1):=Primrec.fst
  have ph:Primrec (fun q:ℕ × List (List Bool × List Bool)=>q.2):=Primrec.snd
  have ef:=Primrec.fst.comp ((yO Y).comp ph pn);have eg:=(yO Y).comp ph (pm.comp pn)
  have es:=qbZ.comp pn;have ei:=pa.comp pn
  have en:Primrec (fun q:ℕ × List (List Bool × List Bool) =>
   (List.range (canonicalSchedule.r q.1-1)).map (fun i =>(q.2.getD q.1 Y).1 ++
     makeSpacer (q.2.getD (canonicalSchedule.m q.1) Y).1
      (q.2.getD (canonicalSchedule.m q.1) Y).2 (canonicalSchedule.a q.1) (i+1))) :=
   Primrec.list_map
    (Primrec.list_range.comp (Xd.comp es (z0 1)))
    (Primrec.list_append.comp (ef.comp Primrec.fst) (ec.comp (Xe (eg.comp Primrec.fst)
      (Xe (ei.comp Primrec.fst) (Xb.comp Primrec.snd (z0 1)))))).to₂
  have ee:=Primrec.list_append.comp (qbP.comp en) ef;have ev:=ec.comp (Xe eg (Xe ei (z0 0)))
  have et:=ec.comp (Xe eg (Xe ei (z0 1)))
  have eu:=Primrec.list_append.comp (Primrec.list_append.comp ef ev) ee
  have ek:=Primrec.list_append.comp (Primrec.list_append.comp ef et) ee
  exact Primrec.list_append.comp ph (Primrec.list_cons.comp (Xe eu ek) (z0 []))
 have ej:Primrec (dualBlockHistory canonicalSchedule):=by
  have er:dualBlockHistory canonicalSchedule=fun n =>Nat.rec [Y] (fun k prev=>ed (k,prev)) n:=by
   funext n;induction n with
   | zero=>rfl
   | succ k ih=>dsimp only[dualBlockHistory,ed,Y];rw[ih]
  rw[er];exact Primrec.nat_rec' Primrec.id (z0 _) (eh.comp Primrec.snd).to₂
 exact Primrec.fst.comp ((yO Y).comp ej Primrec.id)
private lemma qbw : Primrec₂ (fun (i : ℕ) (u : List Bool) => u.drop i) := by
 have Y:Primrec (fun u:List Bool=>u.tail) :=(Primrec.list_casesOn Primrec.id (z0 [])
   (Primrec.snd.comp Primrec.snd).to₂).of_eq (fun u=>by cases u <;> rfl)
 have eb:(fun(i:ℕ) (u:List Bool)=>u.drop i)=fun i u=>Nat.rec u (fun _ acc=>acc.tail) i:=by
  funext i u;induction i with
  | zero=>rfl
  | succ i ih=>dsimp only;rw[←ih,←List.drop_one,List.drop_drop]
 rw[eb];exact Primrec.nat_rec' Primrec.fst Primrec.snd (Y.comp (Primrec.snd.comp Primrec.snd)).to₂
private lemma qcR : Primrec₂ (fun (k : ℕ) (u : List Bool) => u.take k) := by
 have Y:(fun(k:ℕ) (u:List Bool)=>u.take k) =
  fun k u=>(List.reverse ((u.reverse).drop (u.length-k))):=by
  funext k u;rw[List.drop_reverse,List.reverse_reverse];by_cases h:k≤u.length
  · congr 1;omega
  · rw[List.take_of_length_le (by omega),
     show u.length-(u.length-k)=u.length by omega,List.take_length]
 rw[Y]
 exact Primrec.list_reverse.comp (qbw.comp
  (Xd.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst)
  (Primrec.list_reverse.comp Primrec.snd))
end

/-- The decision procedure `canonicalDecide` for `subshiftLanguage canonicalSubshift` is primitive
recursive, and hence Turing computable. -/
theorem canonicalDecide_primrec_and_computable :
    Primrec canonicalDecide ∧ Computable canonicalDecide := by
 have ee:Primrec₂ listInfixBool:=by
  have ed:Primrec (fun xs:List Bool=>xs.foldl Bool.or false) :=
   (Primrec.list_foldl Primrec.id (z0 false) (Primrec.cond (Primrec.fst.comp Primrec.snd)
    (z0 true) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    (fun _=>by congr 1;funext a _;cases a<;>rfl)
  have ej:listInfixBool=fun w u:List Bool =>((List.range (u.length+1)).map
    (fun i=>(u.drop i).take w.length == w)).foldl Bool.or false:=by
   ext w u;unfold listInfixBool
   have : ∀(f:ℕ → Bool) (l:List ℕ) (b:Bool),(l.map f).foldl Bool.or b=(b || l.any f):=by
    intro f l;induction l with
    | nil=>intro b;simp
    | cons a l ih=>intro b;simp[List.any_cons,ih,Bool.or_assoc]
   rw[this,Bool.false_or]
  rw[ej];have eb:Primrec₂ (fun a b:List Bool=>a == b):=by
   have h:(fun a b:List Bool=>a == b) =
    fun a b=>Nat.beq (Encodable.encode a) (Encodable.encode b):=by
    funext a b;cases h1:(a == b)
    · cases hb:Nat.beq (Encodable.encode a) (Encodable.encode b)
      · rfl
      · exact absurd (Encodable.encode_injective (Nat.beq_eq.mp hb)) (beq_eq_false_iff_ne.mp h1)
    · symm;rw[Nat.beq_eq];exact congrArg _ (beq_iff_eq.mp h1)
   have Y:Primrec₂ Nat.beq:=by
    have he:Nat.beq=fun x y:ℕ =>Nat.rec true (fun _ _=>false) ((x-y)+(y-x)):=by
     funext x y;by_cases ec:x=y
     · subst ec;simp
     · have eh:Nat.beq x y=false:=by
        cases hb:Nat.beq x y
        · rfl
        · exact absurd (Nat.beq_eq.mp hb) ec
       obtain⟨m,hm⟩:∃ m,(x-y)+(y-x)=m+1 :=⟨(x-y)+(y-x)-1,by omega⟩
       rw[eh,hm]
    rw[he];exact(Primrec.nat_rec' (Xb.comp Xd (Xd.comp Primrec.snd Primrec.fst))
     (z0 true) (z0 false).to₂).to₂
   rw[h];exact Y.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)
  have ei:Primrec (fun q:(List Bool × List Bool) × ℕ =>
   (q.1.2.drop q.2).take q.1.1.length == q.1.1) :=
   eb.comp
    (qcR.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
     (qbw.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))
    (Primrec.fst.comp Primrec.fst)
  have eg:Primrec (fun p:List Bool × List Bool =>
   (List.range (p.2.length+1)).map (fun i=>(p.2.drop i).take p.1.length == p.1)) :=
   Primrec.list_map
    (Primrec.list_range.comp (Xb.comp (Primrec.list_length.comp Primrec.snd) (z0 1)))
    ei.to₂
  exact ed.comp eg
 have ef:Primrec (fun w:List Bool=>2*w.length+7) :=Xb.comp
   (Xc.comp (z0 2) Primrec.list_length) (z0 7)
 have hp:Primrec canonicalDecide :=ee.comp Primrec.id (qcu.comp ef);exact⟨hp,hp.to_comp⟩

/-- **Theorem 3 (Explicit Parameter-Free Canonical Subshift `X_*`).**
`canonicalSubshift` is an explicit uncountable, uniformly recurrent, topologically minimal,
uniquely ergodic (strictly ergodic), topologically strongly and weakly mixing, zero-entropy binary
subshift whose unique shift-invariant Borel probability measure is measure-theoretically strongly
mixing, weakly mixing, totally ergodic, non-atomic, and of full support; its language is primitive
recursively (hence Turing) decidable via `canonicalDecide`; and its word complexity satisfies
`p_{X_*}(q) <= C * q * log q * (log (log (log q)))^2` for all `q >= 16`, `sum 1 / p_{X_*}(q) =
infty`, and
`p_{X_*}(q) = o(q * log q * (log (log q))^eps)`, `o(q * (log q)^(1 + eps))`, and `o(q^(1 + eps))`
for
every `eps > 0`. -/
theorem canonicalSubshift_main :
    IsSubshift canonicalSubshift ∧
      IsUniformlyRecurrentSubshift canonicalSubshift ∧
      IsMinimalSubshift canonicalSubshift ∧
      IsTopologicallyMixing canonicalSubshift ∧
      IsTopologicallyWeaklyMixing canonicalSubshift ∧
      HasZeroTopologicalEntropy canonicalSubshift ∧
      ¬ canonicalSubshift.Countable ∧
      canonicalSubshift.Infinite ∧
      (∃ μ : MeasureTheory.Measure (ℤ → Bool),
        IsStrictlyErgodicSubshift canonicalSubshift μ ∧
        IsStronglyMixingMeasure μ ∧
        IsWeaklyMixingMeasure μ ∧
        IsTotallyErgodicMeasure μ ∧
        (∀ x : ℤ → Bool, μ {x} = 0) ∧
        ∀ U : Set (ℤ → Bool), IsOpen U → (canonicalSubshift ∩ U).Nonempty → 0 < μ U) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 16 ≤ q →
        (wordComplexity canonicalSubshift q : ℝ) ≤
          C * (q : ℝ) * Real.log (q : ℝ) *
            (Real.log (Real.log (Real.log (q : ℝ)))) ^ 2) ∧
      (¬ Summable (fun q : ℕ => (1 : ℝ) / (wordComplexity canonicalSubshift q : ℝ))) ∧
      (∀ ε : ℝ, 0 < ε →
        Filter.Tendsto
          (fun q : ℕ => (wordComplexity canonicalSubshift q : ℝ) /
            ((q : ℝ) * Real.log (q : ℝ) * (Real.log (Real.log (q : ℝ))) ^ ε))
          Filter.atTop (nhds 0)) ∧
      (∀ ε : ℝ, 0 < ε →
        Filter.Tendsto
          (fun q : ℕ => (wordComplexity canonicalSubshift q : ℝ) /
            ((q : ℝ) * (Real.log (q : ℝ)) ^ (1 + ε)))
          Filter.atTop (nhds 0)) ∧
      (∀ ε : ℝ, 0 < ε →
        Filter.Tendsto
          (fun q : ℕ => (wordComplexity canonicalSubshift q : ℝ) / (q : ℝ) ^ (1 + ε))
          Filter.atTop (nhds 0)) ∧
      (∀ w : List Bool, w ∈ subshiftLanguage canonicalSubshift ↔ canonicalDecide w = true) ∧
      Primrec canonicalDecide ∧
      Computable canonicalDecide := by
 obtain⟨ec,eg,ek,eo,ef,ei,eh,ee⟩ :=dualBlockSubshift_strictlyErgodic_and_mixing qbY
 have eb: ∀ ε : ℝ,0 < ε → Filter.Tendsto
  (fun q:ℕ=>(Xq canonicalSubshift q:ℝ) /
   ((q:ℝ)*(Real.log (q:ℝ))^(1 + ε))) Filter.atTop (nhds 0):=fun ε hε=>by
  have h0:=qae hε;refine WS ((ZU 16).mono (fun q hq=>by
   have ed:(16:ℝ)≤(q:ℝ):=by exact_mod_cast hq
   have :0<Real.log (q:ℝ):=Xy (by linarith)
   positivity))
   ((ZU 16).mono (fun q hq=>?_)) h0
  have ed:(16:ℝ)≤(q:ℝ):=by exact_mod_cast hq
  have ej:1<Real.log (q:ℝ):=ZQ
   (by have et:(69/100:ℝ)<Real.log 2:=by have :=yp;linarith
       have es:Real.log (16:ℝ)=4*Real.log 2:=by
        rw[show (16:ℝ)=(2:ℝ)^4 by norm_num,Real.log_pow];norm_num
       linarith) (Xz (by norm_num) ed)
  have en:Real.log (Real.log (q:ℝ))≤Real.log (q:ℝ) :=
   (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  refine W8 (zz _) (by
   have :=Xy ej;positivity) ?_
  rw[Real.rpow_add (by linarith),Real.rpow_one,←mul_assoc]
  exact Zo (Real.rpow_le_rpow (Xy ej).le en hε.le) (by positivity)
 have Y: ∀ ε : ℝ,0 < ε → Filter.Tendsto
  (fun q:ℕ=>(Xq canonicalSubshift q:ℝ)/(q:ℝ)^(1 + ε))
  Filter.atTop (nhds 0):=fun ε hε=>by
  have h0:=eb 1 one_pos;have h1:=(y1 hε).comp tendsto_natCast_atTop_atTop
  simpa using (h0.mul h1).congr' ((ZU 16).mono (fun q hq=>by
   dsimp only[Function.comp_apply];have ed:(16:ℝ)≤(q:ℝ):=by exact_mod_cast hq
   have er:0<(q:ℝ):=by linarith
   have eu:0<Real.log (q:ℝ):=Xy (by linarith)
   rw[show (1:ℝ)+1=(2:ℕ) by norm_num,Real.rpow_natCast,Real.rpow_add er,Real.rpow_one]
   field_simp))
 have el:Xi canonicalSubshift :=qbE ec.2.1 (by simpa[show (1:ℝ)+1=2 by norm_num] using Y 1 one_pos)
 exact⟨ec,eg,ek,eo,ef,el,ei,eh,ee,yB,qbc,fun _ hε=>qae hε,eb,Y,
  canonicalDecide_iff,canonicalDecide_primrec_and_computable.1,
  canonicalDecide_primrec_and_computable.2⟩
section
open MeasureTheory Filter Finset Set Real Function ENNReal
private lemma qda {v : ℕ → ℝ} (Y : ∀ n, 0 < v n) (ec : Monotone v)
 (ef : Summable (fun n : ℕ => (1 : ℝ) / v n)) :
 Tendsto (fun n : ℕ => (n : ℝ) / v n) atTop (nhds 0) := by
 have eb:=ef.hasSum.tendsto_sum_nat
 have ed:Tendsto (fun n:ℕ =>(∑ j∈range n,(1:ℝ)/v j) - ∑ j∈range (n/2),(1:ℝ)/v j)
  atTop (nhds 0):=by
  have ee:Tendsto (fun n:ℕ=>n/2) atTop atTop :=
   tendsto_atTop.mpr (fun M=>zl.mpr ⟨2*M,fun n hn=>by omega⟩)
  simpa using eb.sub (eb.comp ee)
 refine WS (zm (fun n=>YR (zz n) (Y n).le))
  ((ZU 2).mono (fun n hn=>?_))
  (by simpa using ed.const_mul 2)
 have eg:(∑ j∈range n,(1:ℝ)/v j) - ∑ j∈range (n/2),(1:ℝ)/v j = ∑ j∈Finset.Ico (n/2) n,(1:ℝ)/v j:=by
  have hu:range n=range (n/2)∪Finset.Ico (n/2) n:=by ext j;simp only[Z8,Finset.mem_union,zw];omega
  have hd:Disjoint (range (n/2)) (Finset.Ico (n/2) n) :=X2.mpr (fun _ h1 h2=>by
    simp only[Z8,zw] at h1 h2;omega)
  rw[hu,X8 hd];ring
 simp only[←one_div];rw[eg];have ej:((n-n/2:ℕ):ℝ)*((1:ℝ)/v n) ≤ ∑ j∈Finset.Ico (n/2) n,(1:ℝ)/v j:=by
  have :=Zb (s:=Finset.Ico (n/2) n) (f:=fun _=>(1:ℝ)/v n)
   (g:=fun j=>(1:ℝ)/v j) (fun j hj =>W9 (Y j) (ec (zw.mp hj).2.le))
  simpa[sum_const,Nat.card_Ico,nsmul_eq_mul] using this
 have eh:(n:ℝ)≤2*((n-n/2:ℕ):ℝ):=by exact_mod_cast (show n≤2*(n-n/2) by omega)
 have ei:0<(1:ℝ)/v n:=WR.mpr (Y n);rw[div_eq_mul_one_div];nlinarith
private noncomputable def yG (r : ℕ → ℕ) (ε : ℕ → ℝ) : ℕ → List (ℕ × ℕ)
 | 0 => [(1, r 0)]
 | n + 1 =>
  let Y := yG r ε n;let ec:=Y.getD n (1,2);let dn:=(Y.getD (n/2) (1,2)).1
  let eb:=(r n+1)*ec.1+r n*(ec.2*(3*dn+1))+r n*(r n-1)/2;let ee:=(Y.getD ((n+1)/2) (1,2)).1
  let ed:=max (r (n+1)) (Nat.floor (ε (n+1)*(eb:ℝ)/((3*ee+1:ℕ):ℝ)))
  Y++[(eb,ed)]
private lemma qat (P : zS) (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k)
 {n q : ℕ} (ee : 1 ≤ q) (eh : blockLen P (n - 1) < q)
 (ec : q ≤ spacerFloor P (n + 1)) (ef : spacerFloor P (n + 1) ≤ blockLen P (n + 1))
 (Y : ∀ k ≥ n + 1, spacerFloor P (n + 1) ≤ spacerFloor P k) :
 (Xq (Xp P) q : ℝ) ≤
  7 * (blockLen P n : ℝ) + (6 * (P.r n : ℝ) + 6 * ((n : ℝ) + 1) + 4) * (q : ℝ) := by
 have ej:=dualBlockSubshift_wordComplexity_le P hm hr ha n (spacerFloor P (n+1))
  (range (n+1)) ef Y
  (fun k _ eg=>Z8.mpr (Nat.lt_succ_of_le eg)) ee ec
 have el:blockLen P (P.m n)≤blockLen P n :=(qp P hm hr ha).monotone (hm n)
 have ei:(∑ m∈range (n+1),(3*q+2*blockLen P m+1))≤3*blockLen P n+6*(n+1)*q:=by
  rw[ZL];have hi:(∑ m∈range n,(3*q+2*blockLen P m+1)) ≤ ∑ _m∈range n,(6*q):=Zb (fun m ed=>by
   have eb:m≤n-1:=by have :=Z8.mp ed;omega
   have :=(qp P hm hr ha).monotone eb;omega)
  rw[sum_const,ZM,smul_eq_mul] at hi;have :=qi P hm hr ha n;linarith
 have ek:(if q≤blockLen P n then blockLen P n else 0)≤blockLen P n:=by split_ifs <;> omega
 have hp:=qi P hm hr ha n
 exact_mod_cast (show Xq (Xp P) q≤7*blockLen P n+(6*P.r n+6*(n+1)+4)*q by nlinarith)
private lemma qbd : Tendsto (fun n : ℕ => (2 : ℝ) ^ n / (Nat.factorial n : ℝ)) atTop (nhds 0) := by
 have ec: ∀ n≥4,(2:ℝ)^n/(Nat.factorial n:ℝ)≤4*(2/3:ℝ)^n:=by
  intro n hn;induction n with
  | zero=>omega
  | succ m ihm =>
   by_cases eb:m=3
   · subst eb;norm_num [Nat.factorial]
   · have ih:=ihm (by omega)
     have Y:(3:ℝ)≤((m+1:ℕ):ℝ):=by exact_mod_cast (show 3≤m+1 by omega)
     rw[pow_succ,Nat.factorial_succ,Nat.cast_mul]
     calc
      (2:ℝ)^m*2/(((m+1:ℕ):ℝ)*(Nat.factorial m:ℝ))
        = ((2:ℝ)^m/(Nat.factorial m:ℝ))*(2/((m+1:ℕ):ℝ)):=by ring
      _ ≤ (4*(2/3:ℝ)^m)*(2/3):=mul_le_mul ih
       (W8 (by norm_num) (by norm_num) Y)
       (by positivity) (by positivity)
      _ = 4*(2/3:ℝ)^(m+1):=by rw[pow_succ];ring
 exact WS ((ZU 4).mono (fun _ _=>by positivity))
  ((ZU 4).mono ec)
  (by simpa only[mul_zero] using (WW (r:=(2/3:ℝ)) (by norm_num) (by norm_num)).const_mul 4)
private lemma qcv (P : zS) (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k)
 {ε : ℕ → ℝ} {C₀ C₁ : ℝ} {N₀ N₁ N₂ : ℕ}
 (ew : 0 < C₀) (eC : 0 < C₁) (hε_pos : ∀ n, 0 < ε n)
 (hε_inv : ∀ n, (1 : ℝ) / ε n ≤ C₀ * (2 : ℝ) ^ n)
 (ee : ∀ n, (P.r n : ℝ) ≤ C₁ * (2 : ℝ) ^ n)
 (Y : ∀ n ≥ N₁ + 1, (blockLen P n : ℝ) ≤ (8 / ε n) * (spacerFloor P n : ℝ) ∧
  spacerFloor P n < blockLen P n ∧ blockLen P (n - 1) < spacerFloor P n)
 (eb : ∀ ⦃a b⦄, N₂ ≤ a → a ≤ b → spacerFloor P a ≤ spacerFloor P b)
 (ef : ∀ q, ∃ m ≥ N₂, q ≤ spacerFloor P m)
 (ec : ∀ n ≥ N₂, N₁ + 1 ≤ n ∧ Nat.factorial (n + N₀) ≤ spacerFloor P n) :
 Xi (Xp P) := by
 refine qbE (qL P hm hr ha).2.1 ?_
 rw[zD];intro δ hδ
 have ht:Tendsto (fun n:ℕ =>(56*C₀+6*C₁+16)*((2:ℝ)^n/(Nat.factorial n:ℝ))) atTop (nhds 0):=by
  simpa only[mul_zero] using qbd.const_mul (56*C₀+6*C₁+16)
 have ex: ∀ᶠ n:ℕ in atTop,(56*(1 / ε n)+6*(P.r n:ℝ)+6*((n:ℝ)+1)+4)/(Nat.factorial (n+N₀):ℝ) < δ :=
  (ht.eventually (X9 hδ)).mono (fun n hn=>ZR (by
   have eG:(1:ℝ)≤(2:ℝ)^n:=one_le_pow₀ (by norm_num)
   have eF:(n:ℝ)≤(2:ℝ)^n:=by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
   have et:56*(1 / ε n)+6*(P.r n:ℝ)+6*((n:ℝ)+1)+4≤(56*C₀+6*C₁+16)*(2:ℝ)^n:=by
    linarith [hε_inv n,ee n]
   have er:(Nat.factorial n:ℝ)≤(Nat.factorial (n+N₀):ℝ):=by
    exact_mod_cast Nat.factorial_le (Nat.le_add_right n N₀)
   have eA:(56*(1 / ε n)+6*(P.r n:ℝ)+6*((n:ℝ)+1)+4)/(Nat.factorial (n+N₀):ℝ) ≤
    ((56*C₀+6*C₁+16)*(2:ℝ)^n)/(Nat.factorial n:ℝ) :=
    div_le_div₀ (by positivity) et (Nat.cast_pos.mpr (Nat.factorial_pos n)) er
   rwa[mul_div_assoc] at eA) hn)
 obtain⟨en,ei⟩:=zl.mp ex;set M:=max N₂ en;refine⟨spacerFloor P M+1,fun q hq=>?_⟩
 classical
 have ej:1≤q:=by omega
 have eh:∃ k:ℕ,q≤spacerFloor P (M+k):=by
  obtain⟨m,eo,eD⟩:=ef q
  exact⟨m-M,by
   by_cases hM:M≤m
   · rwa[show M+(m-M)=m by omega]
   · exact eD.trans (eb eo (by omega))⟩
 set k:=Nat.find eh;have ev:0<k:=by
  by_contra h0;have ez:k=0:=by omega
  have hs:q≤spacerFloor P (M+k):=YF eh;rw[ez,Nat.add_zero] at hs;omega
 set n:=M+(k-1);have el:q≤spacerFloor P (n+1):=by
  simpa only[n,show M+(k-1)+1=M+k by omega] using YF eh
 have ed:spacerFloor P n<q :=not_le.mp (YG eh (show k-1<k by omega))
 have eu:N₁+1≤n:=(ec N₂ le_rfl).1.trans (by omega)
 have eE:=qat P hm hr ha ej
  (lt_trans (Y n eu).2.2 ed) el (Y (n+1) (by omega)).2.1.le
  (fun m eo=>eb (by omega) (by omega))
 have ey:(blockLen P n:ℝ)≤(8 / ε n)*(q:ℝ) :=(Y n eu).1.trans (Zo
   (by exact_mod_cast ed.le) (by have :=hε_pos n;positivity))
 have ek:(Nat.factorial (n+N₀):ℝ)≤(q:ℝ):=by exact_mod_cast (ec n (by omega)).2.trans ed.le
 have eB:(0:ℝ)<(q:ℝ):=Nat.cast_pos.mpr ej;rw[Z5,sub_zero,zE (by positivity)]
 refine ZR ?_ (ei n (by omega))
 have eg:(Xq (Xp P) q:ℝ)/(q:ℝ)^2≤(56*(1 / ε n)+6*(P.r n:ℝ)+6*((n:ℝ)+1)+4)/(q:ℝ):=by
  have es:(Xq (Xp P) q:ℝ)≤(56*(1 / ε n)+6*(P.r n:ℝ)+6*((n:ℝ)+1)+4)*(q:ℝ):=by
   have :7*((8 / ε n)*(q:ℝ))=56*(1 / ε n)*(q:ℝ):=by ring
   linarith
  calc
   (Xq (Xp P) q:ℝ)/(q:ℝ)^2
     ≤ ((56*(1 / ε n)+6*(P.r n:ℝ)+6*((n:ℝ)+1)+4)*(q:ℝ))/(q:ℝ)^2:=Zn es (sq_nonneg _)
   _ = (56*(1 / ε n)+6*(P.r n:ℝ)+6*((n:ℝ)+1)+4)/(q:ℝ):=by have :=eB.ne';field_simp
 rw[show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
 exact ZP eg (W8 (by have :=hε_pos n;positivity)
  (by exact_mod_cast Nat.factorial_pos (n+N₀):(0:ℝ)<(Nat.factorial (n+N₀):ℝ))
  ek)
end

/-- **Theorem 4a (General Near-Linear Complexity Realization under Factorial Condensation).**
For every `f : Nat -> Real` that is eventually positive, has `f(q) / q` eventually nondecreasing,
and
satisfies `sum n! / f(n!) < infty`, there exists an admissible schedule `P` whose subshift
`X = dualBlockSubshift P` is uncountable, strictly ergodic, topologically and measure-theoretically
strongly mixing, and has zero topological entropy with `p_X(q) = o(f(q))` as `q -> infty`. -/
theorem exists_minimal_stronglyMixing_of_factorial_summable (f : ℕ → ℝ)
    (hpos : ∀ᶠ q in Filter.atTop, 0 < f q)
    (hmono : ∀ᶠ q in Filter.atTop, f q / (q : ℝ) ≤ f (q + 1) / ((q + 1 : ℕ) : ℝ))
    (hsum : Summable (fun n : ℕ => (Nat.factorial n : ℝ) / f (Nat.factorial n))) :
    ∃ P : StaircaseSchedule, AdmissibleSchedule P ∧
      HasZeroTopologicalEntropy (dualBlockSubshift P) ∧
      Filter.Tendsto
        (fun q : ℕ => (wordComplexity (dualBlockSubshift P) q : ℝ) / f q)
        Filter.atTop (nhds 0) := by
 obtain⟨uz,eJ⟩:=zl.mp (hpos.and hmono);set ev:=max 2 uz;let g:ℕ → ℝ:=fun q=>f q/(q:ℝ)
 have ud: ∀ q≥ev,0<g q:=fun q hq =>div_pos (eJ q (ZP (ZT _ _) hq)).1 (Nat.cast_pos.mpr (by omega))
 have eD: ∀{a b:ℕ},ev≤a → a≤b → g a≤g b:=by
  intro a b ha e3;induction b with
  | zero=>omega
  | succ b ih =>
   rcases eq_or_lt_of_le e3 with rfl | ey
   · exact le_rfl
   · exact(ih (by omega)).trans (eJ b (by omega)).2
 set Y:=ev+3;let u:ℕ → ℝ:=fun n=>g (Nat.factorial (n+Y))
 have eh: ∀ n,ev≤Nat.factorial (n+Y):=fun n =>ZP (by omega:ev≤n+Y) (Nat.self_le_factorial _)
 have ek: ∀ n,0<u n:=fun n=>ud _ (eh n)
 have eV:Monotone u:=fun a b e3 =>eD (eh a) (Nat.factorial_le (by omega))
 have e7:Summable (fun n:ℕ=>(1:ℝ)/u n):=by
  have hs:Summable (fun n:ℕ=>(Nat.factorial (n+Y):ℝ)/f (Nat.factorial (n+Y))) :=
   hsum.comp_injective (fun _ _ (h:_+Y=_+Y)=>Nat.add_right_cancel h)
  refine hs.congr (fun n=>?_)
  dsimp only[Function.comp_apply,u,g];rw[one_div_div]
 let v:ℕ → ℝ:=fun n=>Nat.rec (min (u 0) 1) (fun k prev=>min (u (k+1)) (2*prev)) n
 have eb: ∀ n,0<v n:=fun n=>by
  induction n with
  | zero=>exact lt_min (ek 0) one_pos
  | succ n ih=>exact lt_min (ek (n+1)) (by linarith)
 have eB: ∀ n,v n≤u n:=fun n=>by
  cases n with | zero=>exact min_le_left _ _ | succ n=>exact min_le_left _ _
 have eH: ∀ n,v (n+1)≤2*v n:=fun _=>min_le_right _ _
 have ub: ∀ n,v n≤(2:ℝ)^n:=fun n=>by
  induction n with
  | zero=>exact min_le_right (u 0) 1
  | succ n ih =>
   calc v (n+1)≤2*v n:=eH n
   _ ≤ 2*(2:ℝ)^n:=by linarith
   _ = (2:ℝ)^(n+1):=by rw[pow_succ']
 have eU:Monotone v:=monotone_nat_of_le_succ (fun n =>
  le_min ((eB n).trans (eV (Yu n))) (by linarith [eb n]))
 have en:Summable (fun n:ℕ=>(1:ℝ)/v n):=by
  have uT: ∀ n,(1:ℝ)/v (n+1)≤(1:ℝ)/u (n+1)+(1/2)*((1:ℝ)/v n) :=fun n=>by
    rcases min_cases (u (n+1)) (2*v n) with ⟨ei,_⟩ | ⟨ei,_⟩
    · change (1:ℝ)/min (u (n+1)) (2*v n)≤_;rw[ei]
      linarith [show 0≤(1/2:ℝ)*(1/v n) by have :=eb n;positivity]
    · change (1:ℝ)/min (u (n+1)) (2*v n)≤_;rw[ei];have :(1:ℝ)/(2*v n)=(1/2)*(1/v n):=by ring
      linarith [show (0:ℝ)≤1/u (n+1) by have :=ek (n+1);positivity]
  set U:ℝ:=∑' n,(1:ℝ)/u n;have ok:0≤U:=tsum_nonneg (fun n=>(WR.mpr (ek n)).le)
  refine summable_of_sum_range_le (fun n=>(WR.mpr (eb n)).le) (c:=2/v 0+2*U) (fun M=>?_)
  have om: ∀ K,(∑ n∈Finset.range K,(1:ℝ)/u (n+1))≤U:=fun K=>by
   have uQ:Finset.sum ((Finset.range K).image (fun n=>n+1))
    (fun m=>(1:ℝ)/u m) = ∑ n∈Finset.range K,(1:ℝ)/u (n+1) :=
    XK (fun _ _ _ _ h=>Nat.add_right_cancel h)
   rw[←uQ];exact e7.sum_le_tsum _ (fun n _=>(WR.mpr (ek n)).le)
  cases M with
  | zero=>simp only[Finset.range_zero,Finset.sum_empty];have :=eb 0;positivity
  | succ K =>
   have h1:(∑ n∈Finset.range (K+1),(1:ℝ)/v n)=1/v 0 + ∑ n∈Finset.range K,(1:ℝ)/v (n+1):=by
    rw[Finset.sum_range_succ',add_comm]
   have h2:(∑ n∈Finset.range K,(1:ℝ)/v (n+1))≤U+(1/2) * ∑ n∈Finset.range K,(1:ℝ)/v n:=by
    have :=Zb (s:=Finset.range K) (fun n _=>uT n)
    rw[z8,←Finset.mul_sum] at this;linarith [om K]
   have h3:(∑ n∈Finset.range K,(1:ℝ)/v n) ≤ ∑ n∈Finset.range (K+1),(1:ℝ)/v n:=by
    rw[ZL];linarith [WR.mpr (eb K)]
   have :2/v 0=2*(1/v 0):=by ring
   linarith
 have ef:Filter.Tendsto (fun n=>(1:ℝ)/v n) Filter.atTop (nhds 0) :=en.tendsto_atTop_zero
 have eF:=qda eb eU en;let T:ℕ → ℝ:=fun n=>∑' k:ℕ,(1:ℝ)/v (n+k)
 have eO: ∀ n,Summable (fun k:ℕ=>(1:ℝ)/v (n+k)):=fun n =>
  en.comp_injective (fun _ _ h=>Nat.add_left_cancel h)
 have ej: ∀ n,0<T n:=fun n =>ZQ (by simpa using WR.mpr (eb n))
   ((eO n).le_tsum 0 (fun k _=>(WR.mpr (eb _)).le))
 have eG: ∀ n,T n=(1:ℝ)/v n+T (n+1):=fun n=>by
  dsimp only[T];rw[(eO n).tsum_eq_zero_add];simp only[Nat.add_zero]
  exact congrArg ((1:ℝ)/v n + ·)
   (tsum_congr (fun k=>congrArg (fun m=>(1:ℝ)/v m) (show n+(k+1)=n+1+k by omega)))
 have eZ:Filter.Tendsto T Filter.atTop (nhds 0):=by
  have ul:=en.hasSum.tendsto_sum_nat
  have ei: ∀ n,T n=(∑' j,(1:ℝ)/v j) - ∑ j∈Finset.range n,(1:ℝ)/v j :=fun n=>by
    have :=en.sum_add_tsum_nat_add n
    have hc:(∑' k,(1:ℝ)/v (k+n))=T n:=tsum_congr (fun k=>by congr 2;omega)
    linarith
  have uM:T 0 = ∑' b,(1:ℝ)/v b:=tsum_congr (fun b=>by simp only[zero_add])
  have h0:=(tendsto_const_nhds (x:=T 0)).sub ul;rw[←uM,sub_self] at h0
  exact h0.congr (fun n=>by rw[ei n,uM])
 let ε : ℕ → ℝ:=fun n=>min (1/16) (1/(v n*Real.sqrt (T n)))
 have hε_pos: ∀ n,0 < ε n:=fun n =>
  lt_min (by norm_num) (by have :=eb n;have :=Ww.mpr (ej n);positivity)
 have hε_sum:Summable ε:=by
  refine summable_of_sum_range_le (fun n=>(hε_pos n).le) (c:=2*Real.sqrt (T 0)) (fun M=>?_)
  have uP: ∀ M,(∑ n∈Finset.range M,ε n)≤2*(Real.sqrt (T 0)-Real.sqrt (T M)):=fun M=>by
   induction M with
   | zero=>simp
   | succ M ih =>
    rw[ZL];have hs:=eG M;have u7:T (M+1)≤T M:=by linarith [WR.mpr (eb M)]
    have oK : ε M≤2*(Real.sqrt (T M)-Real.sqrt (T (M+1))):=by
     have h1 : ε M≤(T M-T (M+1))/Real.sqrt (T M):=by
      have :T M-T (M+1)=1/v M:=by linarith
      rw[this,div_div];exact min_le_right _ _
     have uj:T M-T (M+1)=(Real.sqrt (T M)-Real.sqrt (T (M+1))) *
      (Real.sqrt (T M)+Real.sqrt (T (M+1))):=by
      rw[mul_comm,←sq_sub_sq,Real.sq_sqrt (ej M).le,Real.sq_sqrt (ej (M+1)).le]
     have uE:0<Real.sqrt (T M):=Ww.mpr (ej M);have uc:Real.sqrt (T (M+1))≤Real.sqrt (T M):=Wy u7
     have uH:0≤Real.sqrt (T M)-Real.sqrt (T (M+1)):=by linarith
     refine h1.trans ((zF uE).mpr ?_)
     rw[uj];nlinarith only[uc,uH]
    linarith
  linarith [uP M,Wv (T M)]
 have hεv_zero:Filter.Tendsto (fun n=>(1:ℝ)/(ε n*v n)) Filter.atTop (nhds 0):=by
  have eQ:Filter.Tendsto (fun n=>Real.sqrt (T n)) Filter.atTop (nhds 0):=by
   have h0:Filter.Tendsto (Real.sqrt ∘ T) Filter.atTop (nhds (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp eZ
   rwa[Real.sqrt_zero] at h0
  refine YW (fun n=>by have :=hε_pos n;have :=eb n;positivity)
   (fun n=>?_)
   (by have h:=(ef.const_mul 16).add eQ;rwa[mul_zero,add_zero] at h)
  rcases min_cases (1/16:ℝ) (1/(v n*Real.sqrt (T n))) with ⟨ei,_⟩ | ⟨ei,_⟩
  · change (1:ℝ)/(min _ _*v n)≤_;rw[ei]
    calc
     (1:ℝ)/(1/16*v n)=16*(1/v n):=by ring
     _ ≤ 16*(1/v n)+Real.sqrt (T n):=by linarith [Wv (T n)]
  · change (1:ℝ)/(min _ _*v n)≤_;rw[ei];have eK:=(eb n).ne';have oL:=(Ww.mpr (ej n)).ne'
    have uH:0≤16*(1/v n):=YQ (by norm_num) (WR.mpr (eb n)).le
    calc
     (1:ℝ)/(1/(v n*Real.sqrt (T n))*v n)=Real.sqrt (T n):=by field_simp
     _ ≤ 16*(1/v n)+Real.sqrt (T n):=by linarith
 have hε_inv_pow: ∀ n,(1:ℝ) / ε n≤(16+Real.sqrt (T 0))*(2:ℝ)^n:=fun n=>by
  have uA:T n≤T 0:=by
   induction n with
   | zero=>exact le_rfl
   | succ n ih=>linarith [eG n,WR.mpr (eb n)]
  have h1:v n*Real.sqrt (T n)≤Real.sqrt (T 0)*(2:ℝ)^n:=by
   calc
    v n*Real.sqrt (T n)≤(2:ℝ)^n*Real.sqrt (T 0) :=mul_le_mul (ub n) (Wy uA) (Wv _) (by positivity)
    _ = Real.sqrt (T 0)*(2:ℝ)^n:=mul_comm _ _
  have uq:(1:ℝ)≤(2:ℝ)^n:=one_le_pow₀ (by norm_num)
  rcases min_cases (1/16:ℝ) (1/(v n*Real.sqrt (T n))) with ⟨ei,_⟩ | ⟨ei,_⟩
  · change (1:ℝ)/min _ _≤_;rw[ei];norm_num;nlinarith only[uq,Wv (T 0)]
  · change (1:ℝ)/min _ _≤_;rw[ei,one_div_one_div];nlinarith only[h1,uq]
 let eu:ℕ → ℕ:=fun n =>max (64*(n+Y+1)*(if n=0 then Nat.factorial Y else 1))
   (Nat.ceil (32 / ε (n+1)))
 let P:zS:={
  m:=fun n=>n/2
  r:=eu
  a:=fun n=>((yG eu ε n).getD n (1,2)).2 }
 have hm: ∀ n,P.m n≤n:=fun n=>Zw n 2
 have hr: ∀ n,2≤P.r n:=fun n=>ZP (ZP (by omega:2≤64*(n+Y+1))
  (Nat.le_mul_of_pos_right _ (by split_ifs <;> positivity)))
  (ZS _ _)
 have eg: ∀ n,(yG eu ε n).length=n+1:=fun n=>by
  induction n with | zero=>rfl | succ n ih=>simp[yG,ih]
 have ew: ∀ k n,k≤n → (yG eu ε n).getD k (1,2)=(yG eu ε k).getD k (1,2):=by
  intro k n uV;induction n with
  | zero=>cases Nat.eq_zero_of_le_zero uV;rfl
  | succ n ih =>
   rcases eq_or_lt_of_le uV with rfl | ey
   · rfl
   · simp only[yG,List.getD_eq_getElem?_getD]
     rw[List.getElem?_append_left (by rw[eg];omega)];exact ih (by omega)
 have ha: ∀ n,P.r n≤P.a n:=fun n=>by
  cases n with
  | zero=>simp[P,yG]
  | succ n =>
   simp only[P,yG,List.getD_eq_getElem?_getD]
   rw[List.getElem?_append_right (by rw[eg]),eg,Nat.sub_self]
   exact ZS _ _
 have eW: ∀ n,((yG eu ε n).getD n (1,2)).1=blockLen P n:=fun n=>by
  induction n using Nat.strong_induction_on with
  | h n ih =>
   cases n with
   | zero=>rfl
   | succ m =>
    simp only[yG,List.getD_eq_getElem?_getD]
    rw[List.getElem?_append_right (by rw[eg]),eg,Nat.sub_self]
    simp only[List.getElem?_cons_zero,Option.getD_some,←List.getD_eq_getElem?_getD]
    rw[ew (m/2) m (Nat.div_le_self m 2),ih m (Nat.lt_succ_self m),
     ih (m/2) (by omega),q9 P hm hr ha m];rfl
 have eX: ∀ n,P.a (n+1)=max (P.r (n+1))
  (Nat.floor (ε (n+1)*(blockLen P (n+1):ℝ)/((3*blockLen P ((n+1)/2)+1:ℕ):ℝ))):=fun n=>by
  have h1:=eW (n+1)
  conv_lhs=>dsimp only[P];unfold yG
  simp only[List.getD_eq_getElem?_getD] at h1 ew eW ⊢
  rw[List.getElem?_append_right (by rw[eg]),eg,Nat.sub_self]
  simp only[List.getElem?_cons_zero,Option.getD_some];rw[ew ((n+1)/2) n (by omega),eW ((n+1)/2)]
  unfold yG at h1
  rw[List.getElem?_append_right (by rw[eg]),eg,Nat.sub_self,
   List.getElem?_cons_zero,Option.getD_some] at h1
  rw[←h1];rfl
 have eo: ∀ n,P.r n*blockLen P n≤blockLen P (n+1):=fun n=>by
  rw[q9 P hm hr ha n];exact ZP (Z2 _ (Yu _)) (ZP (Nat.le_add_right _ _) (Nat.le_add_right _ _))
 have eR: ∀ k j,64^j*blockLen P k≤blockLen P (k+j):=fun k j=>by
  induction j with
  | zero=>simp
  | succ j ih =>
   have uN:64≤P.r (k+j):=ZP (ZP (by omega:64≤64*(k+j+Y+1))
    (Nat.le_mul_of_pos_right _ (by split_ifs <;> positivity)))
    (ZS _ _)
   calc
    64^(j+1)*blockLen P k=64*(64^j*blockLen P k):=by rw[Nat.pow_succ];ring
    _ ≤ P.r (k+j)*blockLen P (k+j):=zd uN ih
    _ ≤ blockLen P (k+j+1):=eo (k+j)
 have eA: ∀ n≥1,64^n*Nat.factorial (n+Y)≤blockLen P n:=fun n hn=>by
  induction n with
  | zero=>omega
  | succ m ih =>
   cases m with
   | zero =>
    have hs:=eo 0;rw[yi,mul_one] at hs;have og:64*(Y+1)*Nat.factorial Y≤P.r 0:=by simp[P,eu]
    rw[pow_one,show 1+Y=Y+1 by omega,Nat.factorial_succ,←mul_assoc];exact ZP og hs
   | succ m' =>
    have oh:=ih (by omega)
    have um:64*(m'+2+Y)≤P.r (m'+1):=ZP
     (by simp only[Nat.add_one_ne_zero,if_false,mul_one];omega) (ZS _ _)
    calc
     64^(m'+2)*Nat.factorial (m'+2+Y)
       = (64*(m'+2+Y))*(64^(m'+1)*Nat.factorial (m'+1+Y)):=by
        rw[Nat.pow_succ,show m'+2+Y=(m'+1+Y)+1 by omega,Nat.factorial_succ];ring
     _ ≤ P.r (m'+1)*blockLen P (m'+1):=zd um oh
     _ ≤ blockLen P (m'+2):=eo (m'+1)
 set ed:ℝ:=16+Real.sqrt (T 0);have oe:16≤ed:=by dsimp only[ed];linarith [Wv (T 0)]
 set ee:ℝ:=max (64*((Y+2:ℕ):ℝ)*(Nat.factorial Y:ℝ)) (64*ed+1)
 have up:0<ee:=ZQ (by positivity) (ZT _ _)
 have ez: ∀ n,(P.r n:ℝ)≤ee*(2:ℝ)^n:=fun n=>by
  have oa:(n:ℝ)≤(2:ℝ)^n:=by
   exact_mod_cast (show n≤2^n by exact(Nat.lt_two_pow_self (n:=n)).le)
  have uq:(1:ℝ)≤(2:ℝ)^n:=one_le_pow₀ (by norm_num)
  dsimp only[P,eu];rw[Nat.cast_max];refine max_le ?_ ?_
  · have hc:(64*((Y+2:ℕ):ℝ)*(Nat.factorial Y:ℝ))≤ee:=ZS _ _
    have uB:((if n=0 then Nat.factorial Y else 1:ℕ):ℝ)≤(Nat.factorial Y:ℝ):=by
     split_ifs <;> exact_mod_cast (by have :=Nat.factorial_pos Y;omega)
    have uU:((n+Y+1:ℕ):ℝ)≤((Y+2:ℕ):ℝ)*(2:ℝ)^n:=by
     have :n+Y+1≤(Y+2)*2^n:=by have h0:n+1≤2^n:=zf Nat.lt_two_pow_self;nlinarith only[h0]
     exact_mod_cast this
    calc
     ((64*(n+Y+1)*(if n=0 then Nat.factorial Y else 1):ℕ):ℝ)
       = 64*((n+Y+1:ℕ):ℝ)*((if n=0 then Nat.factorial Y else 1:ℕ):ℝ):=by push_cast;ring
     _ ≤ 64*(((Y+2:ℕ):ℝ)*(2:ℝ)^n)*(Nat.factorial Y:ℝ) :=mul_le_mul (Zo uU (by norm_num)) uB
       (by positivity) (by positivity)
     _ = (64*((Y+2:ℕ):ℝ)*(Nat.factorial Y:ℝ))*(2:ℝ)^n:=by ring
     _ ≤ ee*(2:ℝ)^n:=Zp hc (by positivity)
  · have uY:(Nat.ceil (32 / ε (n+1)):ℝ)≤32*(1 / ε (n+1))+1:=by
     have ey:=Nat.ceil_lt_add_one (show 0≤32 / ε (n+1) by have :=hε_pos (n+1);positivity)
     have he:32 / ε (n+1)=32*(1 / ε (n+1)):=div_eq_mul_one_div _ _;linarith
    have uF:=hε_inv_pow (n+1);rw[pow_succ] at uF;have hc:64*ed+1≤ee:=ZT _ _
    have hp:(1:ℝ)≤(2:ℝ)^n:=one_le_pow₀ (by norm_num)
    nlinarith only[uY,uF,hc,hp]
 have eS: ∀ᶠ n in Filter.atTop,1≤n ∧
  (P.r n:ℝ)*((3*blockLen P (n/2)+1:ℕ):ℝ) ≤ ε n*(blockLen P n:ℝ):=by
  have ht:Filter.Tendsto (fun n:ℕ=>4*ed*ee*((2:ℝ)^n)⁻¹)
   Filter.atTop (nhds 0):=by
   simpa only[one_div,inv_pow,mul_zero] using
    (WW (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).const_mul (4*ed*ee)
  refine((ZU 2).and (ht.eventually (X9 one_pos))).mono (fun n ⟨hn2,ey⟩=>⟨by omega,?_⟩)
  have uy:(8:ℝ)^n*(blockLen P (n/2):ℝ)≤(blockLen P n:ℝ):=by
   have h1:=eR (n/2) (n-n/2);rw[show n/2+(n-n/2)=n by omega] at h1
   have h2:8^n≤64^(n-n/2):=by
    rw[show 64=8^2 by norm_num,←Nat.pow_mul]
    exact Yy (by omega) (by omega)
   exact_mod_cast (Z2 _ h2).trans h1
  have un:((3*blockLen P (n/2)+1:ℕ):ℝ)≤4*(blockLen P (n/2):ℝ):=by
   have :=qi P hm hr ha (n/2);exact_mod_cast (show 3*blockLen P (n/2)+1≤4*blockLen P (n/2) by omega)
  have hεp:=hε_pos n
  have h1:(P.r n:ℝ)*(1 / ε n)*((3*blockLen P (n/2)+1:ℕ):ℝ) ≤
   (4*ed*ee*((2:ℝ)^n)⁻¹)*((8:ℝ)^n*(blockLen P (n/2):ℝ)):=by
   calc
    (P.r n:ℝ)*(1 / ε n)*((3*blockLen P (n/2)+1:ℕ):ℝ)
      ≤ (ee*(2:ℝ)^n)*(ed*(2:ℝ)^n)*(4*(blockLen P (n/2):ℝ)) :=
       mul_le_mul (mul_le_mul (ez n) (hε_inv_pow n) (by positivity) (by positivity))
        un (by positivity) (by positivity)
    _ = 4*ed*ee*(4:ℝ)^n*(blockLen P (n/2):ℝ):=by
     have :(2:ℝ)^n*(2:ℝ)^n=(4:ℝ)^n:=by rw[←mul_pow];norm_num
     linear_combination 4*ed*ee*(blockLen P (n/2):ℝ)*this
    _ = (4*ed*ee*((2:ℝ)^n)⁻¹)*((8:ℝ)^n*(blockLen P (n/2):ℝ)):=by
     have :((2:ℝ)^n)⁻¹ * (8:ℝ)^n=(4:ℝ)^n:=by rw[←inv_pow,←mul_pow];norm_num
     linear_combination 4*ed*ee*(blockLen P (n/2):ℝ)*this.symm
  have h2:(P.r n:ℝ)*(1 / ε n)*((3*blockLen P (n/2)+1:ℕ):ℝ)≤(blockLen P n:ℝ) :=
   h1.trans ((mul_le_of_le_one_left (by positivity) ey.le).trans uy)
  have h3:=Zo h2 hεp.le
  have ei : ε n*((P.r n:ℝ)*(1 / ε n)*((3*blockLen P (n/2)+1:ℕ):ℝ)) =
   (P.r n:ℝ)*((3*blockLen P (n/2)+1:ℕ):ℝ):=by field_simp
  rwa[ei] at h3
 obtain⟨et,eI⟩:=zl.mp eS
 have ha_eq: ∀ n≥et,P.a n=Nat.floor
  (ε n*(blockLen P n:ℝ)/((3*blockLen P (n/2)+1:ℕ):ℝ)):=fun n hn=>by
  obtain⟨oM,ug⟩:=eI n hn;obtain⟨m,rfl⟩:=zM (by omega:n≠0)
  rw[eX m,max_eq_right];exact Nat.le_floor ((zG (by positivity)).mpr ug)
 have hP:zA P:=by
  refine⟨hm,Filter.tendsto_atTop.mpr (fun M=>zl.mpr ⟨2*M,fun n hn=>show M≤n/2 by omega⟩),hr,
   Filter.tendsto_atTop.mpr (fun M=>zl.mpr
    ⟨M,fun n hn=>ZP (ZP (by omega:M≤64*(n+Y+1)) (Nat.le_mul_of_pos_right _ (by split_ifs <;>
     positivity)))
     (ZS _ _)⟩),
   ha,?_,?_⟩
  · refine Summable.of_norm_bounded_eventually_nat (hε_sum.mul_left 2) (zl.mpr ⟨et,fun n hn=>?_⟩)
    obtain⟨_,ug⟩:=eI n hn;rw[Real.norm_of_nonneg (by positivity)]
    have oi:(0:ℝ)<(blockLen P n:ℝ):=Nat.cast_pos.mpr (qi P hm hr ha n);rw[zF oi,Nat.cast_add]
    have hC:(elevOffset P n:ℝ) ≤ ε n*(blockLen P n:ℝ):=by
     unfold elevOffset;rw[ha_eq n hn];push_cast
     have uO:(0:ℝ)<3*(blockLen P (n/2):ℝ)+1:=by positivity
     have uS:=Nat.floor_le (show 0 ≤ ε n*(blockLen P n:ℝ) /
      ((3*blockLen P (n/2)+1:ℕ):ℝ) by have :=hε_pos n;positivity)
     push_cast at uS;exact(Zp uS uO.le).trans (by rw[zs _ uO.ne'])
    have hR:(P.r n:ℝ) ≤ ε n*(blockLen P n:ℝ):=by
     have ox:(1:ℝ)≤((3*blockLen P (n/2)+1:ℕ):ℝ):=by exact_mod_cast (by omega)
     exact(le_mul_of_one_le_right (zz _) ox).trans (eI n hn).2
    linarith
  · refine WS ((ZU 1).mono (fun _ _=>by positivity))
     ((ZU 1).mono (fun n hn=>?_))
     (by simpa only[mul_zero] using (WW (r:=(1/16:ℝ))
      (by norm_num:(0:ℝ)≤1/16) (by norm_num)).const_mul (ee^2))
    have h1:(P.r n:ℝ)^2≤ee^2*(4:ℝ)^n:=by
     calc
      (P.r n:ℝ)^2≤(ee*(2:ℝ)^n)^2 :=pow_le_pow_left₀ (by positivity) (ez n) 2
      _ = ee^2*(4:ℝ)^n:=by rw[mul_pow,←pow_mul,mul_comm n 2,pow_mul];norm_num
    have h2:(64:ℝ)^n≤(blockLen P n:ℝ):=by
     have hf:=eA n hn
     have :64^n≤64^n*Nat.factorial (n+Y) :=Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
     exact_mod_cast this.trans hf
    calc
     (P.r n:ℝ)^2/(blockLen P n:ℝ)
       ≤ (ee^2*(4:ℝ)^n)/(64:ℝ)^n :=div_le_div₀ (by positivity) h1 (by positivity) h2
     _ = ee^2*(1/16:ℝ)^n:=by rw[mul_div_assoc,←div_pow];norm_num
 have ec: ∀ n≥et+1,ε n*(blockLen P n:ℝ)≤8*(spacerFloor P n:ℝ)∧spacerFloor P n<blockLen P n ∧
  blockLen P (n-1)<spacerFloor P n:=fun n hn=>by
  have ux:=ha_eq n (by omega)
  set d:=blockLen P (n/2);have oc:0<d:=qi P hm hr ha (n/2)
  have ex:(0:ℝ)<((3*d+1:ℕ):ℝ):=by positivity
  have u6:(2:ℝ)≤(P.a n:ℝ):=by exact_mod_cast ZP (hr n) (ha n)
  have e9 : ε n*(blockLen P n:ℝ)/((3*d+1:ℕ):ℝ)<(P.a n:ℝ)+1:=by rw[ux];exact Nat.lt_floor_add_one _
  have ue:(P.a n:ℝ) ≤ ε n*(blockLen P n:ℝ)/((3*d+1:ℕ):ℝ):=by
   rw[ux];exact Nat.floor_le (by have :=hε_pos n;positivity)
  have eN:(spacerFloor P n:ℝ)=(P.a n:ℝ)*(d:ℝ):=by unfold spacerFloor;push_cast;rfl
  have h1 : ε n*(blockLen P n:ℝ)≤8*(spacerFloor P n:ℝ):=by
   have ow:=(Wo ex).mp e9;have un:((3*d+1:ℕ):ℝ)≤4*(d:ℝ):=by exact_mod_cast (show 3*d+1≤4*d by omega)
   rw[eN];nlinarith only[ow,un,u6,ex,zz (α:=ℝ) d]
  have h2:spacerFloor P n<blockLen P n:=by
   have ol:=(zG ex).mp ue;have hε16 : ε n≤1/16:=min_le_left _ _
   have os:3*(d:ℝ)<((3*d+1:ℕ):ℝ):=by push_cast;linarith
   have uk:(spacerFloor P n:ℝ)<(blockLen P n:ℝ):=by
    rw[eN];have ot:(0:ℝ)<(blockLen P n:ℝ):=Nat.cast_pos.mpr (qi P hm hr ha n)
    nlinarith only[ol,hε16,os,u6,ot,zz (α:=ℝ) d]
   exact_mod_cast uk
  have h3:blockLen P (n-1)<spacerFloor P n:=by
   have hs:(P.r (n-1):ℝ)*(blockLen P (n-1):ℝ)≤(blockLen P n:ℝ):=by
    have :=eo (n-1);rw[show n-1+1=n by omega] at this;exact_mod_cast this
   have hrε : 32 / ε n≤(P.r (n-1):ℝ):=by
    have uL:Nat.ceil (32 / ε n)≤P.r (n-1):=by simp[P,eu,show n-1+1=n by omega]
    exact(YD _).trans (by exact_mod_cast uL)
   have hεp:=hε_pos n;have uX:32*(blockLen P (n-1):ℝ) ≤ ε n*(blockLen P n:ℝ):=by
    have eC:=Zo hs hεp.le;have ut:32 ≤ ε n*(P.r (n-1):ℝ):=by have :=(zF hεp).mp hrε;linarith
    have uC:(0:ℝ)≤(blockLen P (n-1):ℝ):=zz _
    calc
     32*(blockLen P (n-1):ℝ)≤(ε n*(P.r (n-1):ℝ))*(blockLen P (n-1):ℝ) :=Zp ut uC
     _ = ε n*((P.r (n-1):ℝ)*(blockLen P (n-1):ℝ)):=by ring
     _ ≤ ε n*(blockLen P n:ℝ):=eC
   have uC:(0:ℝ)<(blockLen P (n-1):ℝ) :=Nat.cast_pos.mpr (qi P hm hr ha (n-1))
   exact_mod_cast (show (blockLen P (n-1):ℝ)<(spacerFloor P n:ℝ) by linarith)
  exact⟨h1,h2,h3⟩
 have eE: ∀ᶠ n in Filter.atTop,Nat.factorial (n+Y)≤spacerFloor P n:=by
  have ht:Filter.Tendsto (fun n:ℕ=>(8*ed)*(1/32:ℝ)^n)
   Filter.atTop (nhds 0):=by
   simpa only[mul_zero] using (WW (r:=(1/32:ℝ)) (by norm_num) (by norm_num)).const_mul (8*ed)
  refine((ZU (et+1)).and (ht.eventually (X9 one_pos))).mono (fun n ⟨hn,ey⟩=>?_)
  have h1:=(ec n hn).1;have hf:(64:ℝ)^n*(Nat.factorial (n+Y):ℝ)≤(blockLen P n:ℝ):=by
   exact_mod_cast eA n (by omega)
  have hε_lb:(1/(ed*(2:ℝ)^n)) ≤ ε n:=by
   exact(one_div_le (by positivity) (hε_pos n)).mpr (hε_inv_pow n)
  have uX:(32:ℝ)^n=(64:ℝ)^n/(2:ℝ)^n:=by rw[←div_pow];norm_num
  have ut:((32:ℝ)^n/(8*ed))*(Nat.factorial (n+Y):ℝ)≤(spacerFloor P n:ℝ):=by
   have oH:(1/(ed*(2:ℝ)^n))*((64:ℝ)^n*(Nat.factorial (n+Y):ℝ))≤8*(spacerFloor P n:ℝ) :=
    (mul_le_mul hε_lb hf (by positivity) (hε_pos n).le).trans h1
   have ei:(1/(ed*(2:ℝ)^n))*((64:ℝ)^n*(Nat.factorial (n+Y):ℝ)) =
    8*(((32:ℝ)^n/(8*ed))*(Nat.factorial (n+Y):ℝ)):=by
    rw[uX];field_simp
   linarith
  have uG:(1:ℝ)≤(32:ℝ)^n/(8*ed):=by
   rw[one_le_div (by positivity)]
   have :(8*ed)<(32:ℝ)^n:=by
    have eC:=mul_lt_mul_of_pos_right ey (show (0:ℝ)<(32:ℝ)^n by positivity)
    rw[one_mul,mul_assoc,←mul_pow] at eC;norm_num at eC;exact eC
   exact this.le
  exact_mod_cast (le_mul_of_one_le_left (zz _) uG).trans ut
 obtain⟨er,es⟩:=zl.mp ((ZU (et+1)).and eE)
 have el: ∀{a b:ℕ},er≤a → a≤b → spacerFloor P a≤spacerFloor P b:=by
  intro a b ha e3;induction b with
  | zero=>cases Nat.eq_zero_of_le_zero e3;exact le_rfl
  | succ b ih =>
   rcases eq_or_lt_of_le e3 with rfl | ey
   · exact le_rfl
   · have oo:et+1≤b:=ZP (es er le_rfl).1 (by omega)
     exact(ih (by omega)).trans (YT (lt_trans (ec b oo).2.1 (ec (b+1) (by omega)).2.2))
 have eM: ∀ q:ℕ,∃ m≥er,q≤spacerFloor P m:=fun q =>
  ⟨max er q,ZS _ _,ZP (ZP (ZT er q) (Nat.le_add_right _ Y))
   ((Nat.self_le_factorial _).trans (es _ (ZS _ _)).2)⟩
 have eL:Filter.Tendsto (fun n:ℕ =>56*(1/(ε n*v n))+6*((P.r n:ℝ)/v n) +
   (6*((n:ℝ)+1)+4)/v n) Filter.atTop (nhds 0):=by
  have uK:Filter.Tendsto (fun n:ℕ=>(P.r n:ℝ)/v n) Filter.atTop (nhds 0):=by
   have h1:Filter.Tendsto (fun n:ℕ =>(64*((n:ℝ)+(Y:ℝ)+1))/v n) Filter.atTop (nhds 0):=by
    have h:=(eF.add (ef.const_mul ((Y:ℝ)+1))).const_mul 64;simp only[mul_zero,add_zero] at h
    exact h.congr (fun n=>by ring)
   have h2:Filter.Tendsto (fun n:ℕ =>64*(1/(ε (n+1)*v (n+1)))+1/v n) Filter.atTop (nhds 0):=by
    simpa using ((hεv_zero.comp (Xs 1)).const_mul 64).add ef
   refine WS ((ZU 1).mono (fun n _ =>YR (zz _) (eb n).le))
    ((ZU 1).mono (fun n hn=>?_))
    (by simpa only[add_zero] using h1.add h2)
   have eK:=eb n;have um:(P.r n:ℝ)≤64*((n:ℝ)+(Y:ℝ)+1)+(32 / ε (n+1)+1):=by
    dsimp only[P,eu];rw[if_neg (by omega:n≠0),mul_one,Nat.cast_max]
    have uY:=(Nat.ceil_lt_add_one (show 0≤32 / ε (n+1) by have :=hε_pos (n+1);positivity)).le
    refine max_le ?_ ?_
    · push_cast;linarith [show 0≤32 / ε (n+1) by have :=hε_pos (n+1);positivity]
    · linarith [show (0:ℝ)≤64*((n:ℝ)+(Y:ℝ)+1) by positivity]
   have eY:(32 / ε (n+1))/v n≤64*(1/(ε (n+1)*v (n+1))):=by
    rw[div_div];have oC:=eH n;have hε1:=hε_pos (n+1);have ou:=eb (n+1)
    rw[mul_one_div,zp (WM hε1 eK) (WM hε1 ou)];nlinarith only[oC,hε1,eK]
   have hd:=Zn um eK.le;rw[add_div,add_div] at hd;linarith only[hd,eY]
  have uR:Filter.Tendsto (fun n:ℕ=>(6*((n:ℝ)+1)+4)/v n)
   Filter.atTop (nhds 0):=by
   have h:=(eF.const_mul 6).add (ef.const_mul 10);simp only[mul_zero,add_zero] at h
   exact h.congr (fun n=>by ring)
  simpa using ((hεv_zero.const_mul 56).add (uK.const_mul 6)).add uR
 have uw:Filter.Tendsto
  (fun q:ℕ=>(Xq (Xp P) q:ℝ)/f q)
  Filter.atTop (nhds 0):=by
  rw[zD];intro δ hδ;obtain⟨uI,uo⟩:=zD.mp eL δ hδ;set N:=max er uI
  refine⟨spacerFloor P N+1,fun q hq=>?_⟩
  classical
  have e8:∃ k:ℕ,q≤spacerFloor P (N+k):=by
   obtain⟨m,op,oq⟩:=eM q;by_cases ey:m<N
   · exact⟨0,by simpa using oq.trans (el op ey.le)⟩
   · exact⟨m-N,by rwa[show N+(m-N)=m by omega]⟩
  set k:=Nat.find e8;have od:0<k:=by
   by_contra h0;have oA:k=0:=by omega
   have hs:q≤spacerFloor P (N+k):=YF e8;rw[oA,Nat.add_zero] at hs;omega
  set n:=N+(k-1);have eP:er≤n:=by omega
  have uf:et+1≤n:=ZP (es er le_rfl).1 eP
  have e4:spacerFloor P n<q:=not_le.mp (YG e8 (by omega:k-1<k))
  have uh:q≤spacerFloor P (n+1):=by have :=YF e8;rwa[show N+k=n+1 by omega] at this
  have uD:=ec n uf;have oy:=ec (n+1) (by omega)
  have ua:1≤q:=by omega
  have oE:=dualBlockSubshift_wordComplexity_le P hm hr ha n (spacerFloor P (n+1))
   (Finset.range (n+1)) oy.2.1.le
   (fun j hj=>el (by omega) hj)
   (fun j _ oB=>Z8.mpr (Nat.lt_succ_of_le oB)) ua uh
  have ob:blockLen P (P.m n)≤blockLen P n :=(qp P hm hr ha).monotone (hm n)
  have uW:(∑ m∈Finset.range (n+1),(3*q+2*blockLen P m+1))≤3*blockLen P n+6*(n+1)*q:=by
   rw[ZL]
   have ur:(∑ m∈Finset.range n,(3*q+2*blockLen P m+1)) ≤ ∑ _m∈Finset.range n,(6*q):=Zb (fun m eC=>by
    have u7:blockLen P m≤blockLen P (n-1) :=(qp P hm hr ha).monotone (by have :=Z8.mp eC;omega)
    have :=uD.2.2;omega)
   rw[Finset.sum_const,ZM,smul_eq_mul] at ur;have :=qi P hm hr ha n;linarith
  have u8:(if q≤blockLen P n then blockLen P n else 0)≤blockLen P n:=by split_ifs <;> omega
  have u9:=qat P hm hr ha ua
   (lt_trans (ec n (by omega)).2.2 e4) uh
   (ec (n+1) (by omega)).2.1.le
   (fun m eC=>el (by omega) (by omega))
  have oz:(blockLen P n:ℝ)≤(8 / ε n)*(q:ℝ):=by
   have hεp:=hε_pos n;have eT:(spacerFloor P n:ℝ)≤(q:ℝ):=by exact_mod_cast e4.le
   rw[div_mul_eq_mul_div,zG hεp,mul_comm];linarith [uD.1]
  have uZ:Nat.factorial (n+Y)≤q:=ZP (es n eP).2 e4.le;have uu:ev≤q:=ZP (eh n) uZ
  have oD:v n*(q:ℝ)≤ f q:=by
   have oj:v n≤g q:=(eB n).trans (eD (eh n) uZ);have eT:(0:ℝ)<(q:ℝ):=Nat.cast_pos.mpr ua
   exact(zG eT).mp oj
  have ov:0< f q:=(eJ q (ZP (ZT _ _) uu)).1;rw[Z5,sub_zero,zE (YR (zz _) ov.le)]
  have eT:(0:ℝ)<(q:ℝ):=Nat.cast_pos.mpr ua;have eK:=eb n;have hεp:=hε_pos n
  have e0:(Xq (Xp P) q:ℝ)/f q≤56*(1/(ε n*v n))+6*((P.r n:ℝ)/v n)+(6*((n:ℝ)+1)+4)/v n:=by
   calc
    (Xq (Xp P) q:ℝ)/f q
      ≤ (7*((8 / ε n)*(q:ℝ))+(6*(P.r n:ℝ)+6*((n:ℝ)+1)+4)*(q:ℝ))/(v n*(q:ℝ)) :=
       div_le_div₀ (by have :=hε_pos n;positivity) (by linarith) (WM eK eT) oD
    _ = 56*(1/(ε n*v n))+6*((P.r n:ℝ)/v n)+(6*((n:ℝ)+1)+4)/v n:=by
     have oG:=eT.ne';have oJ:=eK.ne';have oF:=(hε_pos n).ne';field_simp;ring
  have ui:=uo n (by omega)
  rw[Z5,sub_zero,zE (by positivity)] at ui
  exact ZR e0 ui
 have uJ:Xi (Xp P):=by
  have oI:=(qL P hm hr ha).2.1
  exact qcv P hm hr ha (by positivity) (by positivity) hε_pos
   hε_inv_pow ez
   (fun n hn=>⟨by
    have h1:=(ec n hn).1;have hεn:=hε_pos n
    rw[div_mul_eq_mul_div,le_div_iff₀' hεn];exact h1,(ec n hn).2⟩)
   (fun _ _ h1 h2=>el h1 h2) eM es
 exact⟨P,hP,uJ,uw⟩

/-- **Theorem 4b (Near-Linear Complexity Realization for Every Summable-Reciprocal Rate).**
For every `f : Nat -> Real` that is eventually positive, has `f(q) / q` eventually nondecreasing,
and
satisfies `sum 1 / f(q) < infty` (in particular `f(q) = q * (log q)^(1 + eps)`,
`f(q) = q * log q * (log (log q))^(1 + eps)`, and every higher iterated-logarithmic convergent
rate), there exists an admissible schedule `P` whose minimal, strictly ergodic, topologically and
measure-theoretically strongly mixing subshift `X = dualBlockSubshift P` has zero topological
entropy and `p_X(q) = o(f(q))`. -/
theorem exists_minimal_stronglyMixing_of_summable_inv (f : ℕ → ℝ)
    (hpos : ∀ᶠ q in Filter.atTop, 0 < f q)
    (hmono : ∀ᶠ q in Filter.atTop, f q / (q : ℝ) ≤ f (q + 1) / ((q + 1 : ℕ) : ℝ))
    (hsum : Summable (fun q : ℕ => (1 : ℝ) / f q)) :
    ∃ P : StaircaseSchedule, AdmissibleSchedule P ∧
      HasZeroTopologicalEntropy (dualBlockSubshift P) ∧
      Filter.Tendsto
        (fun q : ℕ => (wordComplexity (dualBlockSubshift P) q : ℝ) / f q)
        Filter.atTop (nhds 0) := by
 refine exists_minimal_stronglyMixing_of_factorial_summable f hpos hmono ?_
 obtain⟨ek,Y⟩:=zl.mp (hpos.and hmono);set N:=max 2 ek;have eb: ∀{a b:ℕ},N≤a → a≤b → f a≤ f b:=by
  intro a b ha ee;induction b with
  | zero=>omega
  | succ b ih =>
   rcases eq_or_lt_of_le ee with rfl | eu
   · exact le_rfl
   · have h1:=(Y b (by omega)).2
     have ez:=(Y b (by omega)).1
     have en:(0:ℝ)<(b:ℝ):=Nat.cast_pos.mpr (by omega)
     have ej:(0:ℝ)<((b+1:ℕ):ℝ):=by positivity
     have h2:f b*((b+1:ℕ):ℝ)≤ f (b+1)*(b:ℝ) :=(zp en ej).mp h1
     have ev:0< f (b+1):=(Y (b+1) (by omega)).1
     have :f b≤ f (b+1):=by push_cast at h2;nlinarith
     exact(ih (by omega)).trans this
 have ec:Summable (fun k:ℕ =>(Nat.factorial (k+N+1):ℝ)/f (Nat.factorial (k+N+1))):=by
  set S:ℝ:=∑' q:ℕ,(1:ℝ)/f (q+N)
  have ed:Summable (fun q:ℕ=>(1:ℝ)/f (q+N)) :=
   hsum.comp_injective (fun _ _ h=>Nat.add_right_cancel h)
  refine summable_of_sum_range_le (fun k=>YR (zz _) (Y _ (ZP (ZT _ _)
    (ZP (by omega:N≤k+N+1) (Nat.self_le_factorial _)))).1.le)
   (c:=2*S) (fun M=>?_)
  have el: ∀ k:ℕ,(Nat.factorial (k+N+1):ℝ)/f (Nat.factorial (k+N+1)) ≤
   2 * ∑ j∈Finset.Ico (Nat.factorial (k+N)-N) (Nat.factorial (k+N+1)-N),(1:ℝ)/f (j+N):=fun k=>by
   have ew:N≤Nat.factorial (k+N) :=ZP (by omega:N≤k+N) (Nat.self_le_factorial _)
   have ey:Nat.factorial (k+N)≤Nat.factorial (k+N+1) :=Nat.factorial_le (by omega)
   have eg:=Zb
    (s:=Finset.Ico (Nat.factorial (k+N)-N) (Nat.factorial (k+N+1)-N))
    (f:=fun _=>(1:ℝ)/f (Nat.factorial (k+N+1)))
    (g:=fun j=>(1:ℝ)/f (j+N))
    (fun j hj=>by
     obtain⟨h1,h2⟩:=zw.mp hj
     exact W9 (Y _ (by omega)).1 (eb (by omega) (by omega)))
   rw[Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one_div] at eg
   have ef:Nat.factorial (k+N+1)≤2*((Nat.factorial (k+N+1)-N)-(Nat.factorial (k+N)-N)):=by
    have eh:(Nat.factorial (k+N+1)-N)-(Nat.factorial (k+N)-N) =
     Nat.factorial (k+N+1)-Nat.factorial (k+N):=by omega
    rw[eh,Nat.factorial_succ]
    have h1:2*Nat.factorial (k+N)≤(k+N+1)*Nat.factorial (k+N) :=Z2 _ (by omega)
    omega
   have es:0< f (Nat.factorial (k+N+1)):=(Y _ (by omega)).1
   calc
    (Nat.factorial (k+N+1):ℝ)/f (Nat.factorial (k+N+1))
      ≤ (2*(((Nat.factorial (k+N+1)-N)-(Nat.factorial (k+N)-N):ℕ):ℝ))/f (Nat.factorial (k+N+1)) :=
       Zn (by exact_mod_cast ef) es.le
    _ = 2*((((Nat.factorial (k+N+1)-N) -
     (Nat.factorial (k+N)-N):ℕ):ℝ)/f (Nat.factorial (k+N+1))):=by ring
    _ ≤ _:=Zo eg (by norm_num)
  have ex:(∑ k∈Finset.range M,∑ j∈Finset.Ico (Nat.factorial (k+N)-N) (Nat.factorial (k+N+1)-N),
    (1:ℝ)/f (j+N))≤S:=by
   have et:XX (↑(Finset.range M):Set ℕ)
    (fun k=>Finset.Ico (Nat.factorial (k+N)-N) (Nat.factorial (k+N+1)-N)):=by
    intro a _ b _ ee
    have ei: ∀{x y:ℕ},x<y → Disjoint (Finset.Ico (Nat.factorial (x+N)-N) (Nat.factorial (x+N+1)-N))
      (Finset.Ico (Nat.factorial (y+N)-N) (Nat.factorial (y+N+1)-N)) :=
     fun {x y} eu =>
     X2.mpr (fun _ er eo=>by
      have h1:=(zw.mp er).2;have h2:=(zw.mp eo).1
      have h3:Nat.factorial (x+N+1)≤Nat.factorial (y+N) :=Nat.factorial_le (by omega)
      omega)
    exact(lt_or_gt_of_ne ee).elim ei (fun h=>(ei h).symm)
   rw[←Finset.sum_biUnion et];exact ed.sum_le_tsum _ (fun j _ =>(WR.mpr (Y (j+N) (by omega)).1).le)
  calc
   (∑ k∈Finset.range M,(Nat.factorial (k+N+1):ℝ)/f (Nat.factorial (k+N+1)))
     ≤ ∑ k∈Finset.range M,2 * ∑ j∈Finset.Ico (Nat.factorial (k+N)-N) (Nat.factorial (k+N+1)-N),
       (1:ℝ)/f (j+N):=Zb (fun k _=>el k)
   _ = 2 * ∑ k∈Finset.range M,∑ j∈Finset.Ico (Nat.factorial (k+N)-N) (Nat.factorial (k+N+1)-N),
     (1:ℝ)/f (j+N):=by rw[←Finset.mul_sum]
   _ ≤ 2*S:=by linarith
 exact(summable_nat_add_iff (N+1)).mp (ec.congr (fun k=>by rw[Nat.add_assoc]))
section
open MeasureTheory Filter Finset Set Real Function ENNReal
private lemma qcf (P : zS) (hm : ∀ k, P.m k ≤ k) (hr : ∀ k, 2 ≤ P.r k) (ha : ∀ k, P.r k ≤ P.a k)
 (eh : ∀ s, s / 2 ≤ P.m s) (ee : ∀ j, P.r j ≤ j + 2)
 (et : ∀ j, P.a j ≤ j + 2)
 (Y : ∀ s d, 2 ^ d * blockLen P s ≤ blockLen P (s + d)) :
 Xi (Xp P) := by
 refine WS
  ((ZU 1).mono (fun q _=>YR (log_nonneg (by exact_mod_cast y7 (qL P hm hr ha).2.1 q)) (zz q)))
  ((ZU 16).mono (fun q hq=>?_))
  (g:=fun q:ℕ=>(20*(log (q:ℝ))^2)/(q:ℝ))
  (by
   have h:=((y1 one_pos).comp tendsto_natCast_atTop_atTop).const_mul 20;rw[mul_zero] at h
   exact h.congr (fun q=>by simp[Real.rpow_one,mul_div_assoc]))
 have ek:∃ m:ℕ,q≤blockLen P m :=⟨q,(qp P hm hr ha).id_le q⟩;set m:=Nat.find ek;have eH:0<m:=by
  by_contra h0;have eR:m=0:=by omega
  have hs:q≤blockLen P m:=YF ek;rw[eR,yi] at hs;omega
 set t:=m-1;have eg:blockLen P t<q:=not_le.mp (YG ek (by omega:t<m))
 have eu:q≤blockLen P (t+1):=by have :=YF ek;rwa[show t+1=m by omega]
 set n:=2*t+1;have eE:q≤blockLen P (n+1) :=eu.trans ((qp P hm hr ha).monotone (by omega))
 have eo: ∀ s≥n+1,q≤spacerFloor P s:=fun s hs=>by
  have ex:t+1≤P.m s:=ZP (by omega:t+1≤s/2) (eh s)
  have e7:=(qp P hm hr ha).monotone ex;have e3:=ZP (hr s) (ha s);unfold spacerFloor;nlinarith
 have eB:=dualBlockSubshift_wordComplexity_le P hm hr ha n q (range (n+1))
  eE eo (fun s _ eN=>Z8.mpr (Nat.lt_succ_of_le eN)) (by omega) le_rfl
 have eb: ∀ j,blockLen P (j+1)≤8*(j+2)^2*blockLen P j:=fun j=>by
  rw[q9 P hm hr ha j];unfold elevOffset;have ef:=ee j;have eM:=et j
  have e0:=(qp P hm hr ha).monotone (hm j);have ev:=qi P hm hr ha j
  have eW:P.r j*(P.r j-1)/2≤(j+2)^2*blockLen P j :=((Zw _ _).trans (by
    rw[sq];exact zd ef (ZP (Yt _ _) ef))).trans
    (Nat.le_mul_of_pos_right _ ev)
  have eX:P.r j*(P.a j*(3*blockLen P (P.m j)+1))≤4*(j+2)^2*blockLen P j:=by
   have eS:3*blockLen P (P.m j)+1≤4*blockLen P j:=by omega
   calc
    P.r j*(P.a j*(3*blockLen P (P.m j)+1))≤(j+2)*((j+2)*(4*blockLen P j)) :=zd ef (zd eM eS)
    _ = 4*(j+2)^2*blockLen P j:=by ring
  have eK:(P.r j+1)*blockLen P j≤3*(j+2)^2*blockLen P j :=Z2 _ (by nlinarith)
  linarith
 have el:blockLen P n≤(8*(n+2)^2)^(t+1)*blockLen P t:=by
  have hg: ∀ d,t+d≤n → blockLen P (t+d)≤(8*(n+2)^2)^d*blockLen P t:=by
   intro d hd;induction d with
   | zero=>simp
   | succ d ih =>
    calc
     blockLen P (t+d+1)≤8*(t+d+2)^2*blockLen P (t+d):=eb (t+d)
     _ ≤ (8*(n+2)^2)*((8*(n+2)^2)^d*blockLen P t) :=zd (by nlinarith) (ih (by omega))
     _ = (8*(n+2)^2)^(d+1)*blockLen P t:=by rw[Nat.pow_succ];ring
  simpa only[show t+(t+1)=n by omega] using hg (t+1) (by omega)
 have ei:Xq (Xp P) q≤16*(n+2)*(8*(n+2)^2)^(t+1)*q:=by
  have eQ:=(qp P hm hr ha).monotone (hm n)
  have eG:(∑ j∈range (n+1),(3*q+2*blockLen P j+1))≤(n+1)*(3*q+3*blockLen P n):=by
   refine(Zb (g:=fun _=>3*q+3*blockLen P n) (fun j hj=>?_)).trans (by simp[smul_eq_mul])
   have :=(qp P hm hr ha).monotone (by have :=Z8.mp hj;omega:j≤n)
   have :=qi P hm hr ha n;omega
  have eL:(if q≤blockLen P n then blockLen P n else 0)≤blockLen P n:=by split_ifs <;> omega
  have ef:=ee n;have ev:=qi P hm hr ha n;have h1:Xq (Xp P) q≤(3*n+7)*blockLen P n+(9*n+19)*q:=by
   nlinarith only[eB,eQ,eG,eL,ef,ev]
  have h2:blockLen P n≤(8*(n+2)^2)^(t+1)*q :=el.trans (Z1 _ eg.le)
  have es:1≤(8*(n+2)^2)^(t+1):=Yz _ _ (by positivity)
  have ey:(3*n+7)+(9*n+19)≤16*(n+2):=by omega
  calc
   Xq (Xp P) q
     ≤ (3*n+7)*((8*(n+2)^2)^(t+1)*q)+(9*n+19)*((8*(n+2)^2)^(t+1)*q) :=h1.trans (zv (Z1 _ h2)
       (Z1 _ (Nat.le_mul_of_pos_left q es)))
   _ = ((3*n+7)+(9*n+19))*(8*(n+2)^2)^(t+1)*q:=by ring
   _ ≤ 16*(n+2)*(8*(n+2)^2)^(t+1)*q :=Z2 q (Z2 _ ey)
 have eC:(16:ℝ)≤(q:ℝ):=by exact_mod_cast hq
 have eA:(0:ℝ)<(q:ℝ):=by linarith
 have en:(1:ℝ)≤log (q:ℝ):=by
  have e8:log (16:ℝ)=4*log 2:=by rw[show (16:ℝ)=(2:ℝ)^4 by norm_num,log_pow];norm_num
  linarith [yp,Xz (by norm_num) eC]
 have er:(t:ℝ)≤2*log (q:ℝ):=by
  have eJ:(2:ℝ)^t≤(q:ℝ):=by
   have h:=Y 0 t;simp only[yi,mul_one,zero_add] at h;exact_mod_cast h.trans eg.le
  have hl:=Xz (by positivity) eJ
  rw[log_pow] at hl;nlinarith only[hl,zz (α:=ℝ) t,yp]
 have ej:((n+2:ℕ):ℝ)≤(q:ℝ):=by
  have eD:2*t+3≤q:=by
   have h2:2^t≤blockLen P t:=by have h:=Y 0 t;simpa only[yi,mul_one,zero_add] using h
   rcases lt_or_ge t 4 with e4 | eP
   · interval_cases t <;> omega
   · have eO: ∀ k≥4,2*k+2≤2^k:=fun k hk=>by
      induction k with
      | zero=>omega
      | succ j ihj =>
       by_cases hj:j=3
       · subst hj;norm_num
       · have :=ihj (by omega);rw[Nat.pow_succ];omega
     have :=eO t eP;omega
  exact_mod_cast (show n+2≤q from eD)
 have ec:log (Xq (Xp P) q:ℝ)≤20*(log (q:ℝ))^2:=by
  have eT:(0:ℝ)<(Xq (Xp P) q:ℝ) :=Nat.cast_pos.mpr (y7 (qL P hm hr ha).2.1 q)
  have hl:=Xz eT (show (Xq (Xp P) q:ℝ)≤((16*(n+2)*(8*(n+2)^2)^(t+1)*q:ℕ):ℝ) from Zs.mpr ei)
  have ed:(0:ℝ)<((n+2:ℕ):ℝ):=by positivity
  have eV:log ((n+2:ℕ):ℝ)≤log (q:ℝ):=Xz ed ej;have eY:log (16:ℝ)≤log (q:ℝ):=Xz (by norm_num) eC
  have eZ:log (8:ℝ)≤log (q:ℝ) :=Xz (by norm_num) (by linarith)
  set A:ℝ:=16*((n+2:ℕ):ℝ);set B:ℝ:=(8*((n+2:ℕ):ℝ)^2)^(t+1);have eF:0<A:=by positivity
  have ez:0<B:=by positivity
  have ew:((16*(n+2)*(8*(n+2)^2)^(t+1)*q:ℕ):ℝ)=A*B*(q:ℝ):=by simp only[A,B];push_cast;rfl
  rw[ew,log_mul (mul_ne_zero eF.ne' ez.ne') eA.ne',log_mul eF.ne' ez.ne'] at hl
  have eU:log A≤2*log (q:ℝ):=by dsimp only[A];rw[log_mul (by norm_num) ed.ne'];linarith
  have eI:log B≤((t:ℝ)+1)*(3*log (q:ℝ)):=by
   dsimp only[B];rw[log_pow,log_mul (by norm_num) (pow_ne_zero 2 ed.ne'),log_pow]
   have h3:log 8+((2:ℕ):ℝ)*log ((n+2:ℕ):ℝ) ≤
    3*log (q:ℝ):=by rw[show ((2:ℕ):ℝ)=2 by norm_num];linarith
   simpa only[Nat.cast_add,Nat.cast_one] using Zo h3 (zz (t+1))
  nlinarith only[hl,eU,eI,er,en]
 exact Zn ec eA.le
end

/-- **Theorem 5 (Arbitrary Superlinear Subsequence Realization without Summability or
Monotonicity).**
For every `f : Nat -> Real` satisfying `f(q) / q -> +infty` as `q -> infty` (with no monotonicity
or summability
assumption), there exist an admissible schedule `P` and a strictly increasing sequence
`qSeq : Nat -> Nat` such that `X = dualBlockSubshift P` is uncountable, strictly ergodic, and
topologically and measure-theoretically strongly mixing, has zero topological entropy, and obeys
`p_X(qSeq k) / f(qSeq k) -> 0` as `k -> infty`. -/
theorem exists_minimal_stronglyMixing_subsequence_arbitrary_superlinear (f : ℕ → ℝ)
    (hsuper : Filter.Tendsto (fun q : ℕ => f q / (q : ℝ)) Filter.atTop Filter.atTop) :
    ∃ (P : StaircaseSchedule) (qSeq : ℕ → ℕ),
      AdmissibleSchedule P ∧
      HasZeroTopologicalEntropy (dualBlockSubshift P) ∧
      StrictMono qSeq ∧
      Filter.Tendsto
        (fun k : ℕ => (wordComplexity (dualBlockSubshift P) (qSeq k) : ℝ) / f (qSeq k))
        Filter.atTop (nhds 0) := by
 classical
 have hM: ∀ k:ℕ,∃ M:ℕ,1≤M ∧ ∀ q≥M,((k+2:ℕ):ℝ)^4≤ f q/(q:ℝ):=fun k=>by
  obtain⟨M,ut⟩:=zl.mp (hsuper.eventually (ZU (((k+2:ℕ):ℝ)^4)))
  exact⟨max 1 M,ZS _ _,fun q hq=>ut q (ZP (ZT _ _) hq)⟩
 let ey:ℕ → ℕ:=fun k=>Classical.choose (hM k)
 have eu: ∀ k q,ey k≤q → ((k+2:ℕ):ℝ)^4≤ f q/(q:ℝ) :=fun k q hq=>(zk (hM k)).2 q hq
 let Y:ℕ → ℕ:=fun k=>Nat.rec
  (max (ey 0+10) (4*2^3))
  (fun j prev=>max (2*prev+10) (max (ey (j+1)+10) (4*(j+3)^3))) k
 have eh: ∀ k,2*Y k+10≤Y (k+1):=fun _=>ZS _ _
 have eb:StrictMono Y:=Zq (fun k=>by have :=eh k;omega)
 have eS: ∀ k,ey k+10≤Y k:=fun k=>by
  cases k with
  | zero=>exact ZS _ _
  | succ j=>exact ZP (ZS _ _) (ZT _ _)
 have eF: ∀ k,4*(k+2)^3≤Y k:=fun k=>by
  cases k with
  | zero=>exact ZT _ _
  | succ j=>exact ZP (ZT _ _) (ZT _ _)
 classical
 let ec:ℕ → ℕ → Prop:=fun k t=>Y k+1≤t∧t≤2*Y k+1
 have es: ∀{ef eg t},ec ef t → ec eg t → ef=eg:=by
  intro ef eg t h1 h2;rcases WC ef eg with e8 | he | eK
  · have :2*Y ef+10≤Y eg :=(eh ef).trans (eb.monotone (zf e8));dsimp only[ec] at h1 h2;omega
  · exact he
  · have :2*Y eg+10≤Y ef :=(eh eg).trans (eb.monotone (zf eK));dsimp only[ec] at h1 h2;omega
 have en: ∀ ef eg,¬ec ef (Y eg):=by
  intro ef eg ⟨h1,h2⟩;rcases WC ef eg with e8 | rfl | eK
  · have :=(eh ef).trans (eb.monotone (zf e8));omega
  · omega
  · have :=eb eK;omega
 let _:DecidablePred (fun t:ℕ=>∃ k:ℕ,ec k t):=Classical.decPred _
 let _:DecidablePred (fun t:ℕ=>∃ k:ℕ,Y k=t):=Classical.decPred _
 let P:zS:={
  m:=fun t=>if h:∃ k,ec k t then Y (Classical.choose h) else t/2
  r:=fun t =>if h:∃ k,ec k t then Classical.choose h+2
   else if h2:∃ k,Y k=t then 4*(Classical.choose h2+2)^3
   else t+2
  a:=fun t =>if h:∃ k,ec k t then Classical.choose h+2
   else if h2:∃ k,Y k=t then 4*(Classical.choose h2+2)^3
   else t+2 }
 have hm: ∀ t,P.m t≤t:=fun t=>by
  dsimp only[P];split_ifs with h
  · have :=(zk h).1;omega
  · exact Zw t 2
 have hr: ∀ t,2≤P.r t:=fun t=>by
  dsimp only[P];split_ifs with h h2
  · omega
  · set k:=Classical.choose h2;have :1≤(k+2)^3:=Yz 3 _ (by omega);omega
  · omega
 have ha: ∀ t,P.r t≤P.a t:=fun _=>le_rfl
 have er: ∀ t,P.r t≤t+2:=fun t=>by
  dsimp only[P];split_ifs with h h2
  · have h1:Y (Classical.choose h)+1≤t:=(zk h).1
    have h3:Classical.choose h≤Y (Classical.choose h) :=eb.id_le (Classical.choose h);omega
  · have h1:Y (Classical.choose h2)=t:=zk h2;have h3:=eF (Classical.choose h2)
    exact ZP h3 (by omega)
  · exact le_rfl
 have el: ∀ t,2*blockLen P t≤blockLen P (t+1)∧P.r t*blockLen P t≤blockLen P (t+1):=fun t=>by
  rw[q9 P hm hr ha t];have uM:=hr t
  refine⟨ZP (Z2 _ (by omega:2≤P.r t+1)) (ZP (Nat.le_add_right _ _) (Nat.le_add_right _ _)),
   ZP (Z2 _ (Yu _)) (ZP (Nat.le_add_right _ _) (Nat.le_add_right _ _))⟩
 have ek: ∀ s j,2^j*blockLen P s≤blockLen P (s+j):=fun s j=>by
  induction j with
  | zero=>simp
  | succ j ih =>
   calc
    2^(j+1)*blockLen P s=2*(2^j*blockLen P s):=by rw[Nat.pow_succ];ring
    _ ≤ 2*blockLen P (s+j):=Z1 2 ih
    _ ≤ blockLen P (s+j+1):=(el (s+j)).1
 have hP:zA P:=by
  refine⟨hm,?_,hr,?_,ha,?_,?_⟩
  · refine Filter.tendsto_atTop.mpr (fun M=>zl.mpr ⟨2*M+2,fun t ht=>?_⟩)
    dsimp only[P];split_ifs with h
    · have :=(zk h).2;omega
    · omega
  · refine Filter.tendsto_atTop.mpr (fun M=>zl.mpr ⟨max M (2*Y M+2),fun t ht=>?_⟩)
    have h1:M≤t:=ZP (ZS _ _) ht;have h2:2*Y M+2≤t:=ZP (ZT _ _) ht;dsimp only[P];split_ifs with h h'
    · set k:=Classical.choose h;have hk:t≤2*Y k+1:=(zk h).2;have eK:M<k:=by
       by_contra eL;have :=eb.monotone (show k≤M by omega);omega
      omega
    · set k:=Classical.choose h';have hk:Y k=t:=zk h';have eK:M<k:=by
       by_contra eL;have :=eb.monotone (show k≤M by omega);omega
      have hc:k+2≤(k+2)^3:=by
       calc
        k+2=(k+2)*1:=(mul_one _).symm
        _ ≤ (k+2)*(k+2)^2:=Z1 _ (Yz 2 _ (by omega))
        _ = (k+2)^3:=by ring
      omega
    · omega
  · let ei:ℕ → ℝ:=fun t=>10*((t+2:ℕ):ℝ)*(1/2:ℝ)^(t/2)
    let ee:ℕ → ℝ:=fun t =>if h:∃ k,ec k t then
      let k:=Classical.choose h
      (5/4:ℝ)/((k+2:ℕ):ℝ)^2*(1/2:ℝ)^(t-(Y k+1))
     else 0
    have ez:Summable ei:=by
     have e7:Summable (fun t:ℕ=>240*((3/4:ℝ)^t)) :=(WV (by norm_num) (by norm_num)).mul_left 240
     refine Summable.of_norm_bounded e7 (fun t=>?_)
     rw[Real.norm_of_nonneg (by dsimp only[ei];positivity)]
     dsimp only[ei];have ui: ∀ m:ℕ,((m+1:ℕ):ℝ)≤4*(9/8:ℝ)^m:=fun m=>by
      induction m with
      | zero=>norm_num
      | succ m ih =>
       by_cases uH:m<8
       · interval_cases m <;> norm_num
       · have uF:(8:ℝ)≤(m:ℝ):=by exact_mod_cast (show 8≤m by omega)
         have e3:((m+2:ℕ):ℝ)≤(9/8:ℝ)*((m+1:ℕ):ℝ):=by push_cast;linarith
         calc
          ((m+2:ℕ):ℝ)≤(9/8:ℝ)*(4*(9/8:ℝ)^m) :=e3.trans (Zo ih (by norm_num))
          _ = 4*(9/8:ℝ)^(m+1):=by rw[pow_succ'];ring
     have uB:((t+2:ℕ):ℝ)≤12*(9/8:ℝ)^(t/2):=by
      have :t+2≤3*(t/2+1):=by omega
      have uK:((t+2:ℕ):ℝ)≤3*((t/2+1:ℕ):ℝ):=by exact_mod_cast this
      linarith [ui (t/2)]
     have uh:(9/8:ℝ)^(t/2)*(1/2:ℝ)^(t/2)=(9/16:ℝ)^(t/2):=by rw[←mul_pow];norm_num
     have uG:(9/16:ℝ)^(t/2)≤2*(3/4:ℝ)^t:=by
      have :(9/16:ℝ)^(t/2)=(3/4:ℝ)^(2*(t/2)):=by rw[pow_mul];norm_num
      rw[this];rcases Nat.even_or_odd' t with ⟨c,rfl | rfl⟩
      · rw[show 2*c/2=c by omega]
        linarith [show (0:ℝ)<(3/4:ℝ)^(2*c) by positivity]
      · rw[show (2*c+1)/2=c by omega,pow_succ]
        linarith [show (0:ℝ)<(3/4:ℝ)^(2*c) by positivity]
     calc
      10*((t+2:ℕ):ℝ)*(1/2:ℝ)^(t/2)
        ≤ 10*(12*(9/8:ℝ)^(t/2))*(1/2:ℝ)^(t/2) :=Zp (Zo uB (by norm_num))
          (by positivity)
      _ = 120*((9/8:ℝ)^(t/2)*(1/2:ℝ)^(t/2)):=by ring
      _ ≤ 240*(3/4:ℝ)^t:=by rw[uh];linarith
    have ew:Summable ee:=by
     refine summable_of_sum_range_le (fun t=>by
      dsimp only[ee];split_ifs <;> positivity) (c:=5) (fun T=>?_)
     let W:Finset ℕ:=(Finset.range T).filter (fun t=>∃ k,ec k t)
     have ux:(∑ t∈Finset.range T,ee t) = ∑ t∈W,ee t:=by
      symm;refine Finset.sum_subset (Finset.filter_subset _ _) (fun t _ uy=>?_)
      have :¬∃ k,ec k t:=fun h=>uy (ZJ.mpr ⟨‹_›,h⟩)
      simp[ee,dif_neg this]
     rw[ux]
     let ej:ℕ → ℕ × ℕ:=fun t =>
      if h:∃ k,ec k t then (Classical.choose h,t-(Y (Classical.choose h)+1))
      else (0,0)
     have uf:Set.InjOn ej (W:Set ℕ):=by
      intro uE e9 uD eT eE;have h1:=(ZJ.mp e9).2;have h2:=(ZJ.mp eT).2
      simp only[ej,dif_pos h1,dif_pos h2,Prod.mk.injEq] at eE;have up:=(zk h1).1;have uJ:=(zk h2).1
      rw[eE.1] at up eE;omega
     have ud:W.image ej⊆(Finset.range T) ×ˢ (Finset.range T):=by
      intro p hp;obtain⟨t,ht,rfl⟩:=XG.mp hp;obtain⟨ul,ed⟩:=ZJ.mp ht;rw[Z8] at ul
      simp only[ej,dif_pos ed,XI,Z8];have hk:Y (Classical.choose ed)+1≤t:=(zk ed).1
      have uN:Classical.choose ed≤Y (Classical.choose ed) :=eb.id_le (Classical.choose ed)
      exact⟨by omega,by omega⟩
     let ex:ℕ × ℕ → ℝ:=fun p =>(5/4:ℝ)/((p.1+2:ℕ):ℝ)^2*(1/2:ℝ)^p.2
     have eR: ∀ t∈W,ee t=ex (ej t):=fun t ht=>by have ed:=(ZJ.mp ht).2;simp[ee,ej,ex,dif_pos ed]
     have eQ:(∑ k∈Finset.range T,(1:ℝ)/((k+2:ℕ):ℝ)^2)≤1:=by
      have ug: ∀ M,(∑ j∈Finset.range M,((1:ℝ)/((j+1:ℕ):ℝ)-1/((j+2:ℕ):ℝ))) =
       1-1/((M+1:ℕ):ℝ):=fun M=>by
       induction M with
       | zero=>simp
       | succ M ih=>rw[ZL,ih];push_cast;ring
      refine(Zb (fun j _=>?_)).trans ((ug T).le.trans (sub_le_self 1 (by positivity)))
      have h1:(0:ℝ)<((j+1:ℕ):ℝ):=by positivity
      have h2:(0:ℝ)<((j+2:ℕ):ℝ):=by positivity
      rw[div_sub_div _ _ h1.ne' h2.ne',zp (sq_pos_of_pos h2) (WM h1 h2)]
      push_cast;nlinarith only[h1]
     have eI:(∑ j∈Finset.range T,(1/2:ℝ)^j)≤2:=by
      rw[geom_sum_eq (by norm_num:(1/2:ℝ)≠1)]
      have hp:0≤(1/2:ℝ)^T:=by positivity
      norm_num;linarith
     calc
      (∑ t∈W,ee t) = ∑ p∈W.image ej,ex p:=by rw[XK uf];exact Za rfl eR
      _ ≤ ∑ p∈(Finset.range T) ×ˢ (Finset.range T),ex p :=
       Finset.sum_le_sum_of_subset_of_nonneg ud (fun _ _ _=>by dsimp[ex];positivity)
      _ = (5/4:ℝ)*(∑ k∈Finset.range T,(1:ℝ)/((k+2:ℕ):ℝ)^2)*(∑ j∈Finset.range T,(1/2:ℝ)^j):=by
       rw[Finset.sum_product,mul_assoc,Finset.sum_mul,Finset.mul_sum];exact Za rfl (fun k _=>by
        rw[←mul_assoc,Finset.mul_sum]
        exact Za rfl (fun j _=>by dsimp only[ex];ring))
      _ ≤ (5/4:ℝ)*1*2:=by
       have s1:0 ≤ ∑ k∈Finset.range T,(1:ℝ)/((k+2:ℕ):ℝ)^2 :=Zc (fun _ _=>by positivity)
       have s2:0 ≤ ∑ j∈Finset.range T,(1/2:ℝ)^j :=Zc (fun _ _=>by positivity)
       nlinarith only[s1,s2,eQ,eI]
      _ ≤ 5:=by norm_num
    refine Summable.of_norm_bounded (ez.add ew) (fun t=>?_)
    rw[Real.norm_of_nonneg (by positivity)]
    by_cases ed:∃ k,ec k t
    · set k:=Classical.choose ed;obtain⟨uO,eA⟩:=zk ed;have hm_eq:P.m t=Y k:=dif_pos ed
      have hr_eq:P.r t=k+2:=dif_pos ed;have ha_eq:P.a t=k+2:=dif_pos ed
      have eD:elevOffset P t+P.r t≤5*(k+2)*blockLen P (Y k):=by
       unfold elevOffset;rw[hm_eq,hr_eq,ha_eq];have :=qi P hm hr ha (Y k);nlinarith only[this]
      have ev:P.r (Y k)=4*(k+2)^3:=by
       have eU:¬∃ j,ec j (Y k):=fun ⟨j,hj⟩=>en j k hj
       have eo:∃ j,Y j=Y k:=⟨k,rfl⟩;have et:Classical.choose eo=k:=eb.injective (zk eo)
       dsimp only[P];rw[dif_neg eU,dif_pos eo,et]
      set j:=t-(Y k+1);have eG:2^j*(4*(k+2)^3*blockLen P (Y k))≤blockLen P t:=by
       have h1:=(el (Y k)).2;rw[ev] at h1;have h2:=ek (Y k+1) j;have e0:Y k+1+j=t:=by
        have h1:Y k+1≤t:=(zk ed).1;omega
       rw[e0] at h2;exact(Z1 (2^j) h1).trans h2
      have uc:ee t=(5/4:ℝ)/((k+2:ℕ):ℝ)^2*(1/2:ℝ)^j :=dif_pos ed
      have uL:0≤ei t:=by dsimp only[ei];positivity
      have um:(0:ℝ)<(blockLen P (Y k):ℝ) :=Nat.cast_pos.mpr (qi P hm hr ha (Y k))
      have uo:((elevOffset P t+P.r t:ℕ):ℝ)/(blockLen P t:ℝ)≤ee t:=by
       rw[uc]
       calc
        ((elevOffset P t+P.r t:ℕ):ℝ)/(blockLen P t:ℝ)
          ≤ (5*((k+2:ℕ):ℝ)*(blockLen P (Y k):ℝ)) /
           ((2:ℝ)^j*(4*((k+2:ℕ):ℝ)^3*(blockLen P (Y k):ℝ))) :=
           div_le_div₀ (by positivity) (by exact_mod_cast eD) (by positivity) (by exact_mod_cast eG)
        _ = (5/4:ℝ)/((k+2:ℕ):ℝ)^2*(1/2:ℝ)^j:=by rw[one_div_pow];field_simp
      linarith
    · have hm_eq:P.m t=t/2:=dif_neg ed;have uI:=er t
      have eD:elevOffset P t+P.r t≤5*(t+2)*blockLen P (t/2):=by
       unfold elevOffset;rw[hm_eq];have :P.a t=P.r t:=rfl
       rw[this];have h0:=er t;have h1:=qi P hm hr ha (t/2);nlinarith only[h0,h1]
      have eG:2^(t-t/2)*blockLen P (t/2)≤blockLen P t:=by
       have :=ek (t/2) (t-t/2);rwa[show t/2+(t-t/2)=t by omega] at this
      have eH:(1/2:ℝ)^(t-t/2)≤(1/2:ℝ)^(t/2) :=
       pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have um:(0:ℝ)<(blockLen P (t/2):ℝ) :=Nat.cast_pos.mpr (qi P hm hr ha (t/2))
      have uc:0≤ee t:=by dsimp only[ee];split_ifs;positivity
      have uo:((elevOffset P t+P.r t:ℕ):ℝ)/(blockLen P t:ℝ)≤ei t:=by
       dsimp only[ei]
       calc
        ((elevOffset P t+P.r t:ℕ):ℝ)/(blockLen P t:ℝ)
          ≤ (5*((t+2:ℕ):ℝ)*(blockLen P (t/2):ℝ))/((2:ℝ)^(t-t/2)*(blockLen P (t/2):ℝ)) :=
           div_le_div₀ (by positivity) (by exact_mod_cast eD) (by positivity) (by exact_mod_cast eG)
        _ = 5*((t+2:ℕ):ℝ)*(1/2:ℝ)^(t-t/2):=by rw[one_div_pow];field_simp
        _ ≤ 10*((t+2:ℕ):ℝ)*(1/2:ℝ)^(t/2):=by
         have :=Zo eH (show 0≤5*((t+2:ℕ):ℝ) by positivity)
         linarith only[this,show (0:ℝ)≤5*((t+2:ℕ):ℝ)*(1/2:ℝ)^(t/2) by positivity]
      linarith
  · have eW:Filter.Tendsto (fun t:ℕ=>((t+2:ℕ):ℝ)^2/(2:ℝ)^t)
     Filter.atTop (nhds 0):=by
     have h3: ∀ t≥10,((t+2:ℕ):ℝ)^2≤100*(3/2:ℝ)^t:=fun t ht=>by
      induction t with
      | zero=>omega
      | succ m ih =>
       by_cases ub:m=9
       · subst ub;norm_num
       · have uk:=ih (by omega)
         have uw:(9:ℝ)≤(m:ℝ):=by exact_mod_cast (show 9≤m by omega)
         have ur:((m+3:ℕ):ℝ)^2≤(3/2:ℝ)*((m+2:ℕ):ℝ)^2:=by push_cast;nlinarith only[uw]
         calc
          ((m+3:ℕ):ℝ)^2≤(3/2:ℝ)*(100*(3/2:ℝ)^m) :=ur.trans (Zo uk (by norm_num))
          _ = 100*(3/2:ℝ)^(m+1):=by rw[pow_succ'];ring
     refine WS ((ZU 10).mono (fun _ _=>by positivity))
      ((ZU 10).mono (fun t ht=>by
       calc
        ((t+2:ℕ):ℝ)^2/(2:ℝ)^t≤(100*(3/2:ℝ)^t)/(2:ℝ)^t :=Zn (h3 t ht) (by positivity)
        _ = 100*(3/4:ℝ)^t:=by rw[mul_div_assoc,←div_pow];norm_num))
      (by simpa using (WW (by norm_num:(0:ℝ)≤3/4) (by norm_num)).const_mul 100)
    refine YW (fun _=>by positivity) (fun t=>?_) eW
    have h1:(P.r t:ℝ)^2≤((t+2:ℕ):ℝ)^2 :=pow_le_pow_left₀ (by positivity) (by exact_mod_cast er t) 2
    have h2:(2:ℝ)^t≤(blockLen P t:ℝ):=by
     have h:=ek 0 t;rw[yi,mul_one,zero_add] at h;exact_mod_cast h
    exact div_le_div₀ (by positivity) h1 (by positivity) h2
 let qSeq:ℕ → ℕ:=fun k=>blockLen P (Y k)+1
 have eB:StrictMono qSeq:=fun a b uz =>Ys ((qp P hm hr ha) (eb uz))
 have eJ: ∀ k:ℕ,Xq (Xp P) (qSeq k)≤36*(k+2)^3*qSeq k:=fun k=>by
  set nk:=Y k;have hq_le_h1:qSeq k≤blockLen P (nk+1):=by
   have h1:=(el nk).1;have h2:=qi P hm hr ha nk;change blockLen P nk+1≤blockLen P (nk+1);omega
  have eM: ∀ t≥nk+1,qSeq k≤spacerFloor P t:=fun t ht=>by
   by_cases eA:t≤2*nk+1
   · have ed:∃ j,ec j t:=⟨k,ht,eA⟩;have et:Classical.choose ed=k:=es (zk ed) ⟨ht,eA⟩
     have hm_eq:P.m t=nk:=by dsimp only[P];rw[dif_pos ed,et]
     have ha_eq:P.a t=k+2:=by dsimp only[P];rw[dif_pos ed,et]
     unfold spacerFloor;rw[hm_eq,ha_eq];dsimp only[qSeq]
     have :=qi P hm hr ha nk;nlinarith only[this]
   · have eX:nk+1≤P.m t:=by
      dsimp only[P];split_ifs with ed
      · set j:=Classical.choose ed;have hj:=zk ed;have eY:k<j:=by
         by_contra eL;have uu:=eb.monotone (show j≤k by omega)
         have un:t≤2*Y j+1:=hj.2;omega
        have :=(eh k).trans (eb.monotone (zf eY));omega
      · omega
     have hbl_ge:=(qp P hm hr ha).monotone eX;have ha2:2≤P.a t:=ZP (hr t) (ha t)
     unfold spacerFloor;nlinarith only[hq_le_h1,hbl_ge,ha2]
  have eN: ∀ t≥nk+1,P.m t≤nk → P.m t∈({nk}:Finset ℕ):=fun t ht eL=>by
   by_cases eA:t≤2*nk+1
   · have ed:∃ j,ec j t:=⟨k,ht,eA⟩;have et:Classical.choose ed=k:=es (zk ed) ⟨ht,eA⟩
     have hm_eq:P.m t=nk:=by dsimp only[P];rw[dif_pos ed,et]
     exact z6.mpr hm_eq
   · exfalso
     dsimp only[P] at eL;split_ifs at eL with ed
     · set j:=Classical.choose ed;have hj:=zk ed;have eY:k<j:=by
        by_contra h;have uu:=eb.monotone (show j≤k by omega)
        have un:t≤2*Y j+1:=hj.2;omega
       have :=(eh k).trans (eb.monotone (zf eY));omega
     · omega
  have eC:=dualBlockSubshift_wordComplexity_le P hm hr ha nk (qSeq k) {nk}
   hq_le_h1 eM eN (Nat.succ_pos _) le_rfl
  have uj:¬qSeq k≤blockLen P nk:=Nat.not_succ_le_self _
  rw[if_neg uj,zero_add,Finset.sum_singleton] at eC;have ev:P.r nk=4*(k+2)^3:=by
   have eU:¬∃ j,ec j nk:=fun ⟨j,hj⟩=>en j k hj
   have eo:∃ j,Y j=nk:=⟨k,rfl⟩;have et:Classical.choose eo=k:=eb.injective (zk eo)
   dsimp only[P];rw[dif_neg eU,dif_pos eo,et]
  rw[ev] at eC;have eZ:blockLen P (P.m nk)≤blockLen P nk :=(qp P hm hr ha).monotone (hm nk)
  have eO:qSeq k=blockLen P nk+1:=rfl;have uC:1≤(k+2)^3:=Yz 3 _ (by omega)
  nlinarith only[eC,eZ,eO,uC]
 have eP:Filter.Tendsto
  (fun k:ℕ=>(Xq (Xp P) (qSeq k):ℝ)/f (qSeq k))
  Filter.atTop (nhds 0):=by
  have ht:Filter.Tendsto (fun k:ℕ=>(36:ℝ)/((k+2:ℕ):ℝ))
   Filter.atTop (nhds 0) :=
   tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (Xs 2))
  refine YW (fun k=>?_) (fun k=>?_) ht
  · have e4:ey k≤qSeq k:=ZP (Nat.le_of_add_right_le (eS k))
     (ZP ((qp P hm hr ha).id_le (Y k)) (Yu _))
    have ua:=eu k (qSeq k) e4;have eV:(0:ℝ)<(qSeq k:ℝ):=Nat.cast_pos.mpr (by dsimp[qSeq];omega)
    have eE:0< f (qSeq k):=by have :=(zG eV).mp ua;exact ZQ (by positivity) this
    exact YR (zz _) eE.le
  · have e4:ey k≤qSeq k:=ZP (Nat.le_of_add_right_le (eS k))
     (ZP ((qp P hm hr ha).id_le (Y k)) (Yu _))
    have eV:(0:ℝ)<(qSeq k:ℝ):=Nat.cast_pos.mpr (by dsimp[qSeq];omega)
    have uA:((k+2:ℕ):ℝ)^4*(qSeq k:ℝ)≤ f (qSeq k) :=(zG eV).mp (eu k (qSeq k) e4)
    have uq:(Xq (Xp P) (qSeq k):ℝ)≤36*((k+2:ℕ):ℝ)^3*(qSeq k:ℝ):=by exact_mod_cast eJ k
    calc
     (Xq (Xp P) (qSeq k):ℝ)/f (qSeq k)
       ≤ (36*((k+2:ℕ):ℝ)^3*(qSeq k:ℝ))/(((k+2:ℕ):ℝ)^4*(qSeq k:ℝ)) :=
        div_le_div₀ (by positivity) uq (by positivity) uA
     _ = 36/((k+2:ℕ):ℝ):=by field_simp
 have ue:Xi (Xp P) :=qcf P hm hr ha
   (fun s=>by
    dsimp only[P];split_ifs with hw
    · have :=(zk hw).2;omega
    · exact le_rfl)
   er er ek
 exact⟨P,qSeq,hP,ue,eB,eP⟩
section
open MeasureTheory Filter Finset Set Real Function ENNReal
private def qD (w : List Bool) (d : ℕ) : Prop :=∀ i:ℕ,(h:i+d<w.length) → w[i+d]=w[i]
private lemma qaM {w : List Bool} {d : ℕ} (Y : qD w d) :
 ∀ s i : ℕ, (h : i + s * d < w.length) → w[i + s * d] = w[i]
 | 0, i, _ => by simp
 | s + 1, i, h =>
  by
  have h1 : i + s * d + d = i + (s + 1) * d := by ring
  calc
   w[i+(s+1)*d]=w[i+s*d+d]:=by simp only[h1]
   _ = w[i+s*d]:=Y (i+s*d) (by omega)
   _ = w[i]:=qaM Y s i (by omega)
private lemma qcl {w : List Bool} {d₁ d₂ : ℕ} (eg : d₁ < d₂)
 (ef : d₁ + d₂ ≤ w.length) (eb : qD w d₁) (ec : qD w d₂) :
 qD w (d₂ - d₁) := fun i hi => by
 by_cases ed:i+d₂<w.length
 · have Y:i+(d₂-d₁)+d₁=i+d₂:=by omega
   calc
    w[i+(d₂-d₁)]=w[i+(d₂-d₁)+d₁]:=(eb _ (by omega)).symm
    _ = w[i+d₂]:=by simp only[Y]
    _ = w[i]:=ec i ed
 · have Y:i-d₁+d₂=i+(d₂-d₁):=by omega
   have ee:i-d₁+d₁=i:=by omega
   calc
    w[i+(d₂-d₁)]=w[i-d₁+d₂]:=by simp only[Y]
    _ = w[i-d₁]:=ec (i-d₁) (by omega)
    _ = w[i-d₁+d₁]:=(eb (i-d₁) (by omega)).symm
    _ = w[i]:=by simp only[ee]
private lemma qdx {w : List Bool} {d₁ d₂ : ℕ} (h1 : 0 < d₁) (h2 : 0 < d₂) (ed : d₁ + d₂ ≤ w.length)
 (ef : qD w d₁) (ei : qD w d₂) :
 qD w (Nat.gcd d₁ d₂) := by
 suffices H: ∀ s a b:ℕ,a+b=s → 0<a → 0<b → a+b≤w.length → qD w a → qD w b → qD w (Nat.gcd a b) from
  H (d₁+d₂) d₁ d₂ rfl h1 h2 ed ef ei
 intro s;refine Nat.strong_induction_on s (fun s ih a b hs ha hb ee eb ec=>?_)
 rcases WC a b with eg | rfl | eh
 · have Y:Nat.gcd a b=Nat.gcd a (b-a):=by
    conv_lhs=>rw[show b=b-a+a by omega]
    exact Nat.gcd_add_self_right a (b-a)
   rw[Y];exact ih (a+(b-a)) (by omega) a (b-a) rfl ha (by omega) (by omega) eb (qcl eg ee eb ec)
 · simpa only[Nat.gcd_self] using eb
 · have Y:Nat.gcd a b=Nat.gcd (a-b) b:=by
    rw[Nat.gcd_comm]
    conv_lhs=>rw[show a=a-b+b by omega]
    rw[Nat.gcd_add_self_right,Nat.gcd_comm]
   rw[Y];exact ih (a-b+b) (by omega) (a-b) b rfl (by omega) hb (by omega)
    (qcl eh (by omega) ec eb) ec
private noncomputable def yg (w : List Bool) : ℕ :=
 open Classical in
 if h:∃ d:ℕ,0<d∧qD w d then Nat.find h else 1
private lemma qa9 {w : List Bool} (hw : 0 < w.length) : 0 < yg w ∧ yg w ≤ w.length ∧ qD w (yg w) ∧
  ∀ d : ℕ, 0 < d → qD w d → yg w ≤ d := by
 classical
 have Y:∃ d:ℕ,0<d∧qD w d :=⟨w.length,hw,fun _ h=>absurd h (by omega)⟩
 have ec:yg w=Nat.find Y:=dif_pos Y;obtain⟨ee,ed⟩:=YF Y
 have eb: ∀ d:ℕ,0<d → qD w d → yg w≤d:=fun d hd hp=>by rw[ec];exact Nat.find_min' Y ⟨hd,hp⟩
 exact⟨ec▸ee,eb w.length hw (fun _ h=>absurd h (by omega)),ec▸ed,eb⟩
private lemma qbx {w : List Bool} {m : ℕ} (hm : 0 < m) (ed : yg w + m ≤ w.length) (ef : qD w m) :
 yg w ∣ m := by
 obtain⟨hd,_,ee,ec⟩:=qa9 (show 0<w.length by omega)
 have Y:0<Nat.gcd (yg w) m:=Nat.gcd_pos_of_pos_left m hd
 have eb:Nat.gcd (yg w) m=yg w :=WB (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _))
   (ec _ Y (qdx hd hm ed ee ef))
 simpa only[eb] using Nat.gcd_dvd_right (yg w) m
private lemma qdh {w : List Bool} {a : Bool} {d : ℕ} (hd : 0 < d) (ee : d ≤ w.length) (hp : qD w d)
 (ha : w[w.length - d]'(by omega) = a) :
 qD (w ++ [a]) d := fun i hi => by
 have ed:(w++[a]).length=w.length+1:=by simp
 by_cases ec:i+d<w.length
 · rw[List.getElem_append_left ec,List.getElem_append_left (by omega)]
   exact hp i ec
 · have eb:i=w.length-d:=by omega
   have Y:i+d=w.length:=by omega
   simp only[Y,List.getElem_append_right (le_refl w.length),Nat.sub_self,List.getElem_cons_zero]
   rw[List.getElem_append_left (by omega)]
   simpa only[eb] using ha.symm
private lemma qJ {w : List Bool} {x : ℤ → Bool} (hx : x ∈ cylinder w)
 {i : ℕ} (Y : i < w.length) : x (i : ℤ) = w[i] := by
 simpa only[zero_add] using hx ⟨i,Y⟩
private lemma qad {w : List Bool} {z : ℤ → Bool} {m : ℕ}
 (hz : z ∈ cylinder w) (Y : shift^[m] z ∈ cylinder w) :
 qD w m := fun i hi => by
 have h1:=qJ hz hi;have h2:=qJ Y (show i<w.length by omega)
 rw[qw,show (i:ℤ)+(m:ℤ)=((i+m:ℕ):ℤ) by push_cast;ring] at h2
 exact h1.symm.trans h2
private lemma qcG {u : List Bool} {z : ℤ → Bool} {d m : ℕ} (hd : 0 < d) (eg : d + m < u.length)
 (ec : qD u d) (hz : z ∈ cylinder u) (eb : shift^[m] z ∈ cylinder u) :
 ∀ j : ℕ, j * d ≤ m → shift^[j * d] z ∈ cylinder u := by
 have Y: ∀ k:ℕ,d≤k → k<m+u.length → z (k:ℤ)=z (((k-d:ℕ):ℤ)):=fun k eh ei=>by
  by_cases ed:k<u.length
  · rw[qJ hz ed,qJ hz (by omega)]
    simpa only[show k-d+d=k by omega] using ec (k-d) (by omega)
  · have h1:=qJ eb (show k-m<u.length by omega)
    have h2:=qJ eb (show k-d-m<u.length by omega)
    rw[qw,show ((k-m:ℕ):ℤ)+(m:ℤ)=(k:ℤ) by omega] at h1
    rw[qw,show ((k-d-m:ℕ):ℤ)+(m:ℤ)=((k-d:ℕ):ℤ) by omega] at h2
    rw[h1,h2];simpa only[show k-d-m+d=k-m by omega] using ec (k-d-m) (by omega)
 intro j;induction j with
 | zero=>intro _;simpa only[zero_mul,iterate_zero,id_eq] using hz
 | succ j ih =>
  intro ee;have ef:=ih (ZP (Z2 d (Yu j)) ee);intro ⟨i,hi⟩;rw[zero_add,qw]
  have h1:=Y (i+(j+1)*d) (by nlinarith) (by omega)
  have h2:i+(j+1)*d-d=i+j*d:=by rw[show (j+1)*d=j*d+d by ring];omega
  have h3:=qJ ef hi;rw[qw] at h3
  rw[show (i:ℤ)+(((j+1)*d:ℕ):ℤ)=((i+(j+1)*d:ℕ):ℤ) by push_cast;ring,
   h1,h2,show ((i+j*d:ℕ):ℤ)=(i:ℤ)+((j*d:ℕ):ℤ) by push_cast;ring,h3]
private noncomputable def qcS (q M : ℕ) (p : List Bool × Bool) : Prop :=
 p.1.length=q∧yg p.1≤q/(16*M) ∧ ∃ hlt:p.1.length-yg p.1<p.1.length,p.1[p.1.length-yg p.1]'hlt=p.2
private lemma qbB {μ : ZV (ℤ → Bool)} [XY μ] (eo : ∀ x : ℤ → Bool, μ {x} = 0) {δ : ℝ} (hδ : 0 < δ) :
 ∃ L : ℕ, 1 ≤ L ∧ ∀ v : List Bool, v.length = 2 * L + 1 →
  μ.real {y : ℤ → Bool | OccursAt v y (-(L : ℤ))} < δ := by
 let U:(ℤ → Bool) → ℕ → Set (ℤ → Bool):=fun x m =>
  {y:ℤ → Bool | OccursAt (extractWord x (-(m:ℤ)) (2*m+1)) y (-(m:ℤ))}
 have eb: ∀ x m,x∈U x m:=fun x m =>(qk _ x _).mpr (by rw[qe])
 have ee: ∀ x {a b:ℕ},a≤b → ∀{y},y∈U x b → y∈U x a:=by
  intro x a b ek y hy ⟨i,hi⟩;rw[qe] at hi;rw[qx x (-(a:ℤ)) (2*a+1) i hi]
  have hj:i+(b-a)<2*b+1:=by omega
  have h1:=hy ⟨i+(b-a),by rw[qe];exact hj⟩
  rw[qx x (-(b:ℤ)) (2*b+1) (i+(b-a)) hj] at h1
  have ed : -(b:ℤ)+((i+(b-a):ℕ):ℤ) = -(a:ℤ)+(i:ℤ):=by omega
  rwa[ed] at h1
 have er: ∀ x:ℤ → Bool,∃ m:ℕ,1≤m ∧ μ.real (U x m) < δ:=fun x=>by
  have ei:Antitone (U x):=fun _ _ ek _ hy=>ee x ek hy
  have ef:(⋂ m:ℕ,U x m)={x}:=by
   ext y;simp only[XV,XW];refine⟨fun h=>funext (fun k=>?_),fun h m=>h▸eb x m⟩
   set m:=k.natAbs;have hj:(k+(m:ℤ)).toNat<2*m+1:=by omega
   have h1:=h m ⟨(k+(m:ℤ)).toNat,by rw[qe];exact hj⟩
   rw[qx x (-(m:ℤ)) (2*m+1) _ hj] at h1;have ed : -(m:ℤ)+(((k+(m:ℤ)).toNat:ℕ):ℤ)=k:=by omega
   rwa[ed] at h1
  have ht:=tendsto_measure_iInter_atTop
   (fun m=>(yq _ _).nullMeasurableSet) ei
   ⟨0,ZW μ _⟩
  rw[ef,eo x] at ht;have et:Tendsto (fun m=>μ.real (U x m)) atTop (nhds 0):=by
   have h0:=(tendsto_toReal zero_ne_top).comp ht
   simpa only[Function.comp_def,Zg,toReal_zero] using h0
  obtain⟨M,hM⟩:=zl.mp (et.eventually (gt_mem_nhds hδ));exact⟨max 1 M,ZS _ _,hM _ (ZT _ _)⟩
 choose Y es eg using er
 obtain⟨F,hF⟩:=isCompact_univ.elim_finite_subcover (fun x=>U x (Y x))
  (fun _=>qa7 _ _) (fun x _=>ZN.mpr ⟨x,eb x (Y x)⟩)
 refine⟨F.sup Y+1,by omega,fun v hv=>?_⟩
 set L:=F.sup Y+1;set Pv:Set (ℤ → Bool):={y:ℤ → Bool | OccursAt v y (-(L:ℤ))}
 rcases Pv.eq_empty_or_nonempty with he | ⟨ec,eh⟩
 · simpa only[he,measureReal_empty] using hδ
 · obtain⟨x,hxF,hyx⟩:∃ x∈F,ec∈U x (Y x):=by
    have h1:=hF (Set.mem_univ ec);simp only[ZN,exists_prop] at h1;exact h1
   have eu:Y x≤L:=ZP (Finset.le_sup hxF) (Yu _);have en:Pv⊆U x (Y x):=fun z hz ⟨i,hi⟩=>by
    rw[qe] at hi;have hj:i+(L-Y x)<v.length:=by omega
    have ej:z (-(L:ℤ)+((i+(L-Y x):ℕ):ℤ))=v[i+(L-Y x)] :=hz ⟨i+(L-Y x),hj⟩
    have el:ec (-(L:ℤ)+((i+(L-Y x):ℕ):ℤ))=v[i+(L-Y x)] :=eh ⟨i+(L-Y x),hj⟩
    have ed : -(L:ℤ)+((i+(L-Y x):ℕ):ℤ) = -(Y x:ℤ)+(i:ℤ):=by omega
    rw[ed] at ej el;exact(ej.trans el.symm).trans (hyx ⟨i,by rw[qe];exact hi⟩)
   exact ZR (Zj en (ZW μ _)) (eg x)
private noncomputable def qam (X : Set (ℤ → Bool)) (q : ℕ) : Finset (List Bool) :=((yI q).subset
  (show {w:List Bool | w.length=q∧w∈subshiftLanguage X}⊆{w | w.length=q} from
   fun _ h=>h.1)).toFinset
private lemma yx {X : Set (ℤ → Bool)} {q : ℕ} {w : List Bool} :
 w ∈ qam X q ↔ w.length = q ∧ w ∈ subshiftLanguage X :=
 Set.Finite.mem_toFinset _
private lemma qb0 (X : Set (ℤ → Bool)) (q : ℕ) : (qam X q).card = Xq X q := by
 dsimp only[Xq,wordComplexity,qam]
 exact(ncard_eq_toFinset_card {w:List Bool | w.length=q∧w∈subshiftLanguage X}
  ((yI q).subset (fun _ h=>h.1))).symm
private noncomputable def qM (X : Set (ℤ → Bool)) (q : ℕ) : Finset (List Bool) :=
 open Classical in
 (qam X q).filter (fun w =>w++[false]∈subshiftLanguage X∧w++[true]∈subshiftLanguage X)
private lemma qau (x : ℤ → Bool) (j : ℤ) (q : ℕ) :
 extractWord x j (q + 1) = extractWord x j q ++ [x (j + (q : ℤ))] := by
 unfold extractWord;rw[List.range_succ,List.map_append,List.map_singleton]
private lemma qby {X : Set (ℤ → Bool)} (hX : IsSubshift X) (q : ℕ) :
 Xq X (q + 1) = Xq X q + (qM X q).card := by
 classical
 rw[←qb0,←qb0]
 have eo: ∀ w∈qam X q,w++[false]∈subshiftLanguage X∨w++[true]∈subshiftLanguage X:=fun w hw=>by
  obtain⟨eh,ex⟩:=yx.mp hw;obtain⟨x,ek,ei⟩:=(qax hX w).mp ex;have el:extractWord x 0 q=w:=by
   have :=(qk w x 0).mp ei;rwa[eh] at this
  have ec:w++[x (q:ℤ)]∈subshiftLanguage X :=⟨x,ek,0,(qk _ x 0).mpr (by
    rw[show (w++[x (q:ℤ)]).length=q+1 by simp[eh],qau,zero_add,el])⟩
  cases hb:x (q:ℤ) <;> rw[hb] at ec
  · exact Or.inl ec
  · exact Or.inr ec
 let F0:Finset (List Bool):=(qam X q).image (fun w =>
  if w++[false]∈subshiftLanguage X then w++[false] else w++[true])
 let F1:Finset (List Bool):=(qM X q).image (fun w=>w++[true])
 have ed: ∀ u:List Bool,u.length=q → ∀ b:Bool,List.take q (u++[b])=u :=
  fun u hu b=>by rw[List.take_append_of_le_length hu.ge,List.take_of_length_le hu.le]
 have Y:F0.card=(qam X q).card :=card_image_of_injOn (fun u hu v hv h=>by
  have h1:=congrArg (List.take q) h;have ev:=(yx.mp hu).1;have ew:=(yx.mp hv).1
  split_ifs at h1 <;> rwa[ed u ev,ed v ew] at h1)
 have eb:F1.card=(qM X q).card:=card_image_of_injOn (fun _ _ _ _ h=>List.append_inj_left' h rfl)
 have en:Disjoint F0 F1:=X2.mpr (fun z er et=>by
  obtain⟨u,_,rfl⟩:=XG.mp er;obtain⟨v,hv,ej⟩:=XG.mp et;obtain⟨_,es,_⟩:=ZJ.mp hv
  split_ifs at ej with huf
  · have :=List.append_inj_right' ej rfl;simp at this
  · have eu:u=v:=(List.append_inj_left' ej rfl).symm
    exact huf (eu▸es))
 have ef:qam X (q+1)=F0∪F1:=by
  ext z;simp only[Finset.mem_union,yx,F0,F1,Finset.mem_image,qM,ZJ];refine⟨fun ⟨hzlen,hzL⟩=>?_,?_⟩
  · obtain⟨x,ek,ei⟩:=(qax hX z).mp hzL;have eg:z=extractWord x 0 q++[x (q:ℤ)]:=by
     have :=(qk z x 0).mp ei;rw[hzlen,qau,zero_add] at this;exact this.symm
    set w:=extractWord x 0 q
    have hw:w.length=q∧w∈subshiftLanguage X :=⟨qe _ _ _,⟨x,ek,0,(qk w x 0).mpr (by rw[qe])⟩⟩
    cases hb:x (q:ℤ)
    · left;refine⟨w,hw,?_⟩;rw[eg,hb] at hzL ⊢;rw[if_pos hzL]
    · rw[eg,hb] at hzL ⊢;by_cases ee:w++[false]∈subshiftLanguage X
      · right;exact⟨w,⟨hw,ee,hzL⟩,rfl⟩
      · left;exact⟨w,hw,if_neg ee⟩
  · rintro (⟨w,hw,rfl⟩ | ⟨w,⟨hw,_,hwt⟩,rfl⟩)
    · split_ifs with ee
      · exact⟨by simp[hw.1],ee⟩
      · exact⟨by simp[hw.1],(eo w (yx.mpr hw)).resolve_left ee⟩
    · exact⟨by simp[hw.1],hwt⟩
 rw[ef,card_union_of_disjoint en,Y,eb]
private lemma qb1 {X : Set (ℤ → Bool)} (hX : IsSubshift X)
 {K : ℕ} (hK : 1 ≤ K) (ed : ∀ N : ℕ, ∃ M ≥ N, Xq X M < K * M)
 (Q : ℕ) (hQ : 1 ≤ Q) :
 ∃ q ≥ Q, (qM X q).card ≤ 4 * K ∧ Xq X q ≤ 4 * K * q := by
 have Y:Monotone (Xq X):=monotone_nat_of_le_succ (fun q=>by rw[qby hX q];exact Nat.le_add_right _ _)
 obtain⟨M,er,ei⟩:=ed (6*Q);set n:=M/3;have eg:Q≤n:=by omega
 have ef: ∀ m:ℕ,Xq X n + ∑ q∈Finset.Ico n (n+m),(qM X q).card=Xq X (n+m):=fun m=>by
  induction m with
  | zero=>simp
  | succ m ih =>
   rw[Nat.add_succ,sum_Ico_succ_top (by omega),←add_assoc,ih,qby hX]
 have en:K*M≤4*K*n:=by
  calc
   K*M≤K*(4*n):=Z1 K (by omega:M≤4*n)
   _ = 4*K*n:=by ring
 have eo:∑ q∈Finset.Ico n (2*n),(qM X q).card≤4*K*n:=by
  have h1:=ef n;rw[show n+n=2*n by ring] at h1
  have h2:Xq X (2*n)≤Xq X M:=Y (by omega)
  linarith
 have el:∃ q∈Finset.Ico n (2*n),(qM X q).card≤4*K:=by
  by_contra eb;push Not at eb
  have ek:∑ _∈Finset.Ico n (2*n),(4*K+1) ≤ ∑ q∈Finset.Ico n (2*n),(qM X q).card :=
   Zb (fun q hq=>eb q hq)
  rw[sum_const,Nat.card_Ico,smul_eq_mul,show 2*n-n=n by omega] at ek
  have :=hK;nlinarith
 obtain⟨q,ej,ee⟩:=el;obtain⟨ec,_⟩:=zw.mp ej
 have eh:Xq X q≤4*K*q :=ZP (Y (by omega)) (ZP ei.le (ZP en (Z1 (4*K) ec)))
 exact⟨q,ZP eg ec,ee,eh⟩
private lemma qO {X : Set (ℤ → Bool)} (Y : IsSubshift X)
 {x : ℤ → Bool} (hx : x ∈ X) (m : ℕ) : shift^[m] x ∈ X := by
 simpa only[←qG] using yD Y (m:ℤ) hx
private lemma qbJ {X : Set (ℤ → Bool)} (hX : IsSubshift X) {q : ℕ}
 {x y : ℤ → Bool} (hx : x ∈ X) (hy : y ∈ X)
 (h0 : extractWord x 0 q = extractWord y 0 q) :
 ∀ m : ℕ, (∀ i < m, extractWord (shift^[i] x) 0 q ∉ qM X q) → ∀ k < q + m, x (k : ℤ) = y (k : ℤ)
 | 0, _, k, hk =>
  by
  have h1 := qx x 0 q k (by omega)
  have h2:=qx y 0 q k (by omega)
  have h3:(extractWord x 0 q)[k]'(by rw[qe];omega) =
   (extractWord y 0 q)[k]'(by rw[qe];omega):=by simp only[h0]
  simp only[zero_add] at h1 h2;exact h1.symm.trans (h3.trans h2)
 | m+1,hno,k,hk =>
  by
  have ih:=qbJ hX hx hy h0 m (fun i hi=>hno i (by omega))
  rcases lt_or_eq_of_le (Vi.mp hk) with eg | rfl
  · exact ih k eg
  · set w:=extractWord (shift^[m] x) 0 q
    have eh:extractWord (shift^[m] y) 0 q=w:=List.ext_getElem
     (by simp[w,qe]) (fun i ef _=>by
      rw[qe] at ef;simp only[w,qx _ 0 q i ef,zero_add,qw]
      have :(i:ℤ)+(m:ℤ)=((i+m:ℕ):ℤ):=by push_cast;ring
      rw[this];exact(ih (i+m) (by omega)).symm)
    have Y:w++[x (((q+m:ℕ):ℤ))]∈subshiftLanguage X :=⟨shift^[m] x,qO hX hx m,0,(qk _ _ 0).mpr (by
      rw[show (w++[x (((q+m:ℕ):ℤ))]).length=q+1 by simp[w,qe],qau,zero_add,qw,
       show (q:ℤ)+(m:ℤ)=((q+m:ℕ):ℤ) by push_cast;ring])⟩
    have eb:w++[y (((q+m:ℕ):ℤ))]∈subshiftLanguage X :=⟨shift^[m] y,qO hX hy m,0,(qk _ _ 0).mpr (by
      rw[show (w++[y (((q+m:ℕ):ℤ))]).length=q+1 by simp[w,qe],qau,zero_add,eh,qw,
       show (q:ℤ)+(m:ℤ)=((q+m:ℕ):ℤ) by push_cast;ring])⟩
    have ei:w∈qam X q:=yx.mpr ⟨qe _ _ _,⟨shift^[m] x,qO hX hx m,0,
      (qk w _ 0).mpr (by simp only[w,qe])⟩⟩
    have ed:=hno m (ze m);by_contra ee
    have ec:w++[false]∈subshiftLanguage X∧w++[true]∈subshiftLanguage X:=by
     cases hxb:x (((q+m:ℕ):ℤ)) <;> cases hyb:y (((q+m:ℕ):ℤ))
     · exact absurd (hxb.trans hyb.symm) ee
     · rw[hxb] at Y;rw[hyb] at eb;exact⟨Y,eb⟩
     · rw[hxb] at Y;rw[hyb] at eb;exact⟨eb,Y⟩
     · exact absurd (hxb.trans hyb.symm) ee
    classical
    exact ed (ZJ.mpr ⟨ei,ec⟩)
private lemma qav {X : Set (ℤ → Bool)} (hX : IsSubshift X) {q : ℕ} {x : ℤ → Bool} (hx : x ∈ X)
 (ef : ∀ i ≤ Xq X q, extractWord (shift^[i] x) 0 q ∉ qM X q) :
 (∀ m : ℕ, extractWord (shift^[m] x) 0 q ∉ qM X q) ∧ ∃ p : ℕ, 1 ≤ p ∧ p ≤ Xq X q ∧
   ∀ n ≥ Xq X q, x (((n + p : ℕ) : ℤ)) = x (n : ℤ) := by
 set W:=Xq X q
 have ec:Set.MapsTo (fun i:ℕ=>extractWord (shift^[i] x) 0 q)
  (↑(range (W+1)):Set ℕ) (qam X q:Set (List Bool)):=fun i _ =>
  yx.mpr ⟨qe _ _ _,⟨shift^[i] x,qO hX hx i,0,(qk _ _ 0).mpr (by rw[qe])⟩⟩
 obtain⟨a,ha,b,hb,ek,eg⟩:=V9 (by rw[qb0,ZM];exact ze W) ec
 wlog hlt:a<b generalizing a b
 · exact this b hb a ha ek.symm eg.symm (lt_of_le_of_ne (le_of_not_gt hlt) ek.symm)
 set p:=b-a;have eu:a≤W:=Vi.mp (Z8.mp ha);have ev:b≤W:=Vi.mp (Z8.mp hb)
 have Y: ∀ t:ℕ,extractWord (shift^[a+t] x) 0 q∉qM X q ∧
  extractWord (shift^[a+t] x) 0 q=extractWord (shift^[a+p+t] x) 0 q:=by
  intro t;refine Nat.strong_induction_on t (fun t ih=>?_)
  have eb:extractWord (shift^[a+t] x) 0 q=extractWord (shift^[a+p+t] x) 0 q:=by
   cases t with
   | zero=>simpa only[add_zero,show a+p=b by omega] using eg
   | succ s =>
    obtain⟨eo,el⟩:=ih s (ze s)
    have eh:=qbJ hX (qO hX hx (a+s))
     (qO hX hx (a+p+s)) el 1
     (fun i hi=>by
      have ed:i=0:=by omega
      simpa only[ed,iterate_zero,id_eq] using eo)
    refine List.ext_getElem (by simp[qe]) (fun i ei _=>?_)
    rw[qe] at ei;simp only[qx _ 0 q i ei,zero_add,qw];have h1:=eh (i+1) (by omega)
    simp only[qw] at h1;convert h1 using 2 <;> (push_cast;ring)
  have ee:extractWord (shift^[a+t] x) 0 q∉qM X q:=by
   by_cases et:t<p
   · exact ef (a+t) (by omega)
   · obtain⟨es,er⟩:=ih (t-p) (by omega)
     have ej:a+p+(t-p)=a+t:=by omega
     rw[←ej,←er];exact es
  exact⟨ee,eb⟩
 refine⟨fun m=>?_,p,by omega,by omega,fun n hn=>?_⟩
 · by_cases en:m≤W
   · exact ef m en
   · simpa only[show a+(m-a)=m by omega] using (Y (m-a)).1
 · set t:=n-a
   have h1:=qbJ hX (qO hX hx (a+t))
    (qO hX hx (a+p+t)) (Y t).2 1
    (fun i hi=>by
     have ed:i=0:=by omega
     simpa only[ed,iterate_zero,id_eq] using (Y t).1) 0 (by omega)
   simp only[qw,Nat.cast_zero,zero_add] at h1;have e1:a+t=n:=by omega
   have e2:a+p+t=n+p:=by omega
   rw[e1,e2] at h1;exact h1.symm
private lemma qb7 {X : Set (ℤ → Bool)} (hX : IsSubshift X) {μ : ZV (ℤ → Bool)} [XY μ]
 (eQ : zo shift μ μ) (eI : ∀ x : ℤ → Bool, μ {x} = 0)
 (q : ℕ) :
 μ {y ∈ X | ∀ i : ℕ, shiftInt (-(i : ℤ)) y ∉ ⋃ w ∈ qM X q, cylinder w} = 0 := by
 classical
 let S:Set (ℤ → Bool):=⋃ w∈qM X q,cylinder w;have eh:zi S :=measurableSet_biUnion _ (fun _ _=>q5 _)
 have ei: ∀ z:ℤ → Bool,z∈S↔extractWord z 0 q∈qM X q:=fun z=>by
  simp only[S,ZN,exists_prop]
  refine⟨fun ⟨w,hw,hz⟩=>?_,fun h =>⟨extractWord z 0 q,h,(qk _ z 0).mpr (by rw[qe])⟩⟩
  have ez:=(yx.mp (ZJ.mp hw).1).1;have ef:=(qk w z 0).mp hz;rw[ez] at ef;rwa[ef]
 let Nb:Set (ℤ → Bool):={y∈X | ∀ i:ℕ,shiftInt (-(i:ℤ)) y∉S};have ec:zi Nb:=by
  have ef:Nb=X ∩ ⋂ i:ℕ,(shiftInt (-(i:ℤ)) ⁻¹' S)ᶜ:=by ext y;simp[Nb]
  rw[ef];exact hX.1.measurableSet.inter (Xg (fun i =>(eh.preimage (qP (-(i:ℤ))).measurable).compl))
 have es: ∀ m:ℕ,shift^[m] ⁻¹' Nb⊆Nb:=fun m y hy =>⟨by
   have h1:=yD hX (-(m:ℤ)) hy.1;change shiftInt (-(m:ℤ)) (shift^[m] y)∈X at h1
   rwa[←qG,←yl,neg_add_cancel,qbI] at h1,
   fun i=>by
    have h1:=hy.2 (i+m);change shiftInt (-((i+m:ℕ):ℤ)) (shift^[m] y)∉S at h1
    rwa[←qG,←yl,show -((i+m:ℕ):ℤ)+(m:ℤ) = -(i:ℤ) by push_cast;ring] at h1⟩
 have eu:Antitone (fun m:ℕ=>shift^[m] ⁻¹' Nb):=fun a b eR y hy=>by
  have h1:shift^[b-a] (shift^[a] y)∈Nb:=by rw[←iterate_add_apply,show b-a+a=b by omega];exact hy
  exact es (b-a) h1
 have ht:=tendsto_measure_iInter_atTop
  (fun m=>(ec.preimage (yC.iterate m)).nullMeasurableSet) eu
  ⟨0,ZW μ _⟩
 have ej:(fun m:ℕ=>μ (shift^[m] ⁻¹' Nb))=fun _=>μ Nb :=
  funext (fun m=>(eQ.iterate m).measure_preimage ec.nullMeasurableSet)
 change Tendsto (fun m=>μ (shift^[m] ⁻¹' Nb)) _ _ at ht;rw[ej] at ht
 have ee : μ Nb = μ (⋂ m:ℕ,shift^[m] ⁻¹' Nb) :=tendsto_nhds_unique tendsto_const_nhds ht
 set W:=Xq X q
 have eg:(⋂ m:ℕ,shift^[m] ⁻¹' Nb) ⊆ ⋃ p∈Finset.Icc 1 W,{y:ℤ → Bool | ∀ k:ℤ,y (k+(p:ℤ))=y k}:=by
  intro y hy;have eM:y∈X:=(XV.mp hy 0).1
  have eB: ∀ k:ℤ,extractWord (shiftInt k y) 0 q∉qM X q:=fun k=>by
   rw[←ei];have h1:=(XV.mp hy k.natAbs).2 (k.natAbs-k).toNat
   change shiftInt (-(((k.natAbs-k).toNat:ℕ):ℤ)) (shift^[k.natAbs] y)∉S at h1
   rwa[←qG,←yl,show -(((k.natAbs-k).toNat:ℕ):ℤ)+(k.natAbs:ℤ)=k by omega] at h1
  have eK: ∀ m:ℕ,∃ p∈Finset.Icc 1 W,∀ k:ℤ,(W:ℤ)-(m:ℤ)≤k → y (k+(p:ℤ))=y k:=fun m=>by
   have eN:shiftInt (-(m:ℤ)) y∈X:=yD hX (-(m:ℤ)) eM;obtain⟨_,p,eF,eL,eA⟩:=qav hX eN (fun i _=>by
    simpa only[←qG,←yl,add_comm (i:ℤ)] using eB (-(m:ℤ)+(i:ℤ)))
   refine⟨p,X0.mpr ⟨eF,eL⟩,fun k hk=>?_⟩
   have h1:=eA (k+(m:ℤ)).toNat (by omega)
   dsimp only[shiftInt] at h1;convert h1 using 2 <;> omega
  choose et eb eo using eK
  have en:∃ p∈Finset.Icc 1 W,∀ M:ℕ,∃ m≥M,et m=p:=by
   by_contra h;push Not at h;choose ey hM using h
   let M':ℕ → ℕ:=fun p=>if hp:p∈Finset.Icc 1 W then ey p hp else 0
   set Y:=(Finset.Icc 1 W).sup M';have eP:ey (et Y) (eb Y)≤Y:=by
    simpa only[M',dif_pos (eb Y)] using Finset.le_sup (f:=M') (eb Y)
   exact hM (et Y) (eb Y) Y eP rfl
  obtain⟨p,eO,eD⟩:=en;exact Set.mem_iUnion₂.mpr ⟨p,eO,fun k=>by
   obtain⟨m,hm,eH⟩:=eD (W+k.natAbs)
   rw[←eH];exact eo m k (by omega)⟩
 have ed: ∀ p∈Finset.Icc 1 W,μ {y:ℤ → Bool | ∀ k:ℤ,y (k+(p:ℤ))=y k}=0:=fun p hp=>by
  have eF:0<p:=(X0.mp hp).1;have eC:(p:ℤ)≠0:=by omega
  have el:({y:ℤ → Bool | ∀ k:ℤ,y (k+(p:ℤ))=y k}).Finite:=by
   refine Set.Finite.of_finite_image (f:=fun(y:ℤ → Bool) (i:Fin p)=>y (i.1:ℤ))
    (toFinite _) (fun eE ev eG er ef=>funext (fun k=>?_))
   have ek: ∀(y:ℤ → Bool),(∀ n:ℤ,y (n+(p:ℤ))=y n) → ∀ q':ℤ,∀ r:ℤ,y (r+(p:ℤ)*q')=y r:=fun y hy q'=>by
    refine Int.induction_on q' (fun r=>by simp)
     (fun n ih r=>by rw[show r+(p:ℤ)*(n+1)=r+(p:ℤ)*n+(p:ℤ) by ring,hy,ih])
     (fun n ih r=>by rw[←hy (r+(p:ℤ)*(-n-1)),show r+(p:ℤ)*(-n-1)+(p:ℤ)=r+(p:ℤ)*(-n) by ring,ih])
   have hk:k=k % (p:ℤ)+(p:ℤ)*(k/(p:ℤ)):=(Int.emod_add_mul_ediv k p).symm
   have hr:(k % (p:ℤ)).toNat<p:=by
    have :=Int.emod_lt_of_pos k (show (0:ℤ)<p by omega)
    have :=Int.emod_nonneg k eC;omega
   have eJ:(((k % (p:ℤ)).toNat:ℕ):ℤ)=k % (p:ℤ) :=Int.toNat_of_nonneg (Int.emod_nonneg k eC)
   have ew:=congrFun ef ⟨(k % (p:ℤ)).toNat,hr⟩;dsimp only at ew;rw[eJ] at ew
   rw[hk,ek eE ev,ek eG er,ew]
  have ex:{y:ℤ → Bool | ∀ k:ℤ,y (k+(p:ℤ))=y k} ⊆ ⋃ x∈el.toFinset,({x}:Set (ℤ → Bool)):=fun x hx =>
   Set.mem_iUnion₂.mpr ⟨x,el.mem_toFinset.mpr hx,rfl⟩
  exact W2 ex (WB ((Y6 _ _).trans_eq (Finset.sum_eq_zero (fun x _=>eI x))) bot_le)
 rw[ee];exact W2 eg (WB ((Y6 _ _).trans_eq (Finset.sum_eq_zero ed)) bot_le)
private lemma qc1 {μ : ZV (ℤ → Bool)} [XY μ] (ek : zo shift μ μ) {S : Set (ℤ → Bool)} (hS : zi S) :
 μ {z ∈ S | ∀ t : ℕ, 1 ≤ t → shift^[t] z ∉ S} = 0 := by
 set E:Set (ℤ → Bool):={z∈S | ∀ t:ℕ,1≤t → shift^[t] z∉S};have hE:zi E:=by
  have el:E=S ∩ ⋂ t:ℕ,⋂ (_:1≤t),(shift^[t] ⁻¹' S)ᶜ:=by ext z;simp[E]
  rw[el];exact hS.inter (Xg (fun t =>Xg (fun _=>(hS.preimage (yC.iterate t)).compl)))
 have eg:Pairwise (Function.onFun Disjoint fun n:ℕ=>shiftInt (-(n:ℤ)) ⁻¹' E):=by
  intro a b ec
  wlog hlt:a<b generalizing a b
  · exact(this ec.symm (lt_of_le_of_ne (le_of_not_gt hlt) ec.symm)).symm
  refine X1.mpr (fun y eh ej=>?_)
  have ed:shift^[b-a] (shiftInt (-(b:ℤ)) y)=shiftInt (-(a:ℤ)) y:=by rw[←qG,←yl];congr 1;omega
  exact ej.2 (b-a) (by omega) (ed.symm▸eh.1)
 have Y:∑' n:ℕ,μ (shiftInt (-(n:ℤ)) ⁻¹' E)≤1:=by
  rw[←measure_iUnion eg (fun _=>hE.preimage (qP _).measurable)]
  exact(Zi (subset_univ _)).trans_eq measure_univ
 have eb: ∀ n:ℕ,μ (shiftInt (-(n:ℤ)) ⁻¹' E) = μ E:=fun n =>ye ek (-(n:ℤ)) hE
 simp only[eb] at Y;by_contra ei;have ef: ∀ M:ℕ,(M:ENNReal) * μ E≤1:=fun M=>by
  calc
   (M:ENNReal) * μ E = ∑ _∈range M,μ E:=by simp
   _ ≤ ∑' _:ℕ,μ E:=ENNReal.sum_le_tsum _
   _ ≤ 1:=Y
 have ee:0<(μ E).toReal:=toReal_pos ei (ZW μ E);obtain⟨M,hM⟩:=exists_nat_gt (1/(μ E).toReal)
 have h1:=toReal_mono one_ne_top (ef M);rw[WX,toReal_natCast,toReal_one] at h1
 linarith [(Wo ee).mp hM]
private lemma qb2 {q MK Y : ℕ} {p : List Bool × Bool}
 (ev : 1 ≤ MK) (ed : p.1.length = q) (eb : 0 < Y)
 (en : ¬ qcS q MK p) {eh : ℤ → Bool}
 (ef : eh ∈ cylinder (p.1 ++ [p.2])) (et : shift^[Y] eh ∈ cylinder (p.1 ++ [p.2])) :
 q < 16 * MK * Y := by
 have ez:q/(16*MK)<Y:=by
  by_contra eg;push Not at eg
  have ej: ∀ z:ℤ → Bool,z∈cylinder (p.1++[p.2]) → z∈cylinder p.1 :=fun z hz ⟨u,hu⟩=>by
    have h1:z (0+(u:ℤ))=(p.1++[p.2])[u]'(by simp;omega):=hz ⟨u,by simp;omega⟩
    rwa[List.getElem_append_left hu] at h1
  have eo:qD p.1 Y:=qad (ej _ ef) (ej _ et);set d:=yg p.1
  have eA:0<q:=Yq (by rintro rfl;simp at eg;omega)
  obtain⟨eB,_,ey,ek⟩:=qa9 (w:=p.1) (by omega)
  have ee:d≤Y:=ek Y eb eo
  have ex:16*Y≤q:=ZP
   (by simpa only[mul_one] using Z2 Y (Z1 16 ev))
   (ZP (Z1 (16*MK) eg) (V7 q (16*MK)))
  obtain⟨r,ei⟩:=qbx eb (by rw[ed];exact ZP (Ym ee Y) (by omega)) eo
  have el:p.1[q-Y]'(by omega)=p.2:=by
   have h1:=qJ ef (show p.1.length<(p.1++[p.2]).length by simp)
   have h2:=qJ (ej _ et) (show q-Y<p.1.length by omega)
   rw[qw,show ((q-Y:ℕ):ℤ)+(Y:ℤ)=(q:ℤ) by omega] at h2
   rw[List.getElem_append_right (le_refl _)] at h1
   simp only[Nat.sub_self,List.getElem_cons_zero] at h1;rw[ed] at h1;exact h2.symm.trans h1
  have ec:(r-1)*d=Y-d:=by
   calc
    (r-1)*d=r*d-1*d:=Nat.sub_mul r 1 d
    _ = d*r-d:=by rw[mul_comm r d,one_mul]
    _ = Y-d:=by rw[←ei]
  have eu:p.1[p.1.length-d]'(by omega)=p.2:=by
   rw[←el];have ew:=qaM ey (r-1) (q-Y) (by rw[ec];omega)
   have es:q-Y+(r-1)*d=p.1.length-d:=by rw[ec];omega
   have er: ∀ u (hu:u<p.1.length),u=p.1.length-d →
    p.1[p.1.length-d]'(by omega)=p.1[u]'hu:=by rintro _ _ rfl;rfl
   exact(er _ (by rw[ec];omega) es).trans ew
  exact en ⟨ed,ZP ee eg,by omega,eu⟩
 have h1:=Yp q (16*MK);have h2:=Vg q (show 0<16*MK by omega)
 have h3:=Z1 (16*MK) ez;linarith
private lemma qcH {q MK d τ' : ℕ} {p p' : List Bool × Bool}
 {x z : ℤ → Bool} (Y : p.1.length = q) (ed : p'.1.length = q)
 (ec : 0 < d) (en : d ≤ q / (16 * MK)) (eB : 16 * d ≤ q)
 (eu : qD (p.1 ++ [p.2]) d) (hτ'1 : 1 ≤ τ') (eF : τ' < d)
 (et : z = shift^[τ'] x) (ew : x ∈ cylinder (p'.1 ++ [p'.2]))
 (es : z ∈ cylinder (p.1 ++ [p.2]))
 (ef : shiftInt (-(d : ℤ)) z ∈ cylinder (p.1 ++ [p.2])) :
 qcS q MK p' := by
 set z':=shiftInt (-(d:ℤ)) z;have ex:shift^[d] z'=z:=by
  dsimp only[z'];rw[←qG,←yl,add_neg_cancel,qbI]
 have ev: ∀ u:ℕ,x (u:ℤ)=z' (((u+(d - τ'):ℕ):ℤ)):=fun u=>by
  dsimp only[z'];rw[et,←qG,←yl];dsimp only[shiftInt];congr 1;omega
 have ee:qD (p'.1++[p'.2]) d:=fun i hi=>by
  have eD:i+d≤q:=by simp[ed] at hi;omega
  have h1:=qJ ew hi;have h2:=qJ ew (show i<(p'.1++[p'.2]).length by omega)
  rw[←h1,←h2,ev (i+d),ev i];set k:=i+d+(d - τ');by_cases eE:k≤q
  · rw[qJ ef (by simp[Y];omega),qJ ef (by simp[Y];omega)]
    simpa only[show i+(d - τ')+d=k by omega] using eu (i+(d - τ')) (by simp[Y];omega)
  · have el:=qJ es (show k-d<(p.1++[p.2]).length by simp[Y];omega)
    have ek:=qJ es (show k-2*d<(p.1++[p.2]).length by simp[Y];omega)
    rw[←ex,qw] at el ek;rw[show ((k-d:ℕ):ℤ)+(d:ℤ)=(k:ℤ) by omega] at el
    rw[show ((k-2*d:ℕ):ℤ)+(d:ℤ)=((i+(d - τ'):ℕ):ℤ) by omega] at ek
    rw[el,ek];simpa only[show k-2*d+d=k-d by omega] using eu (k-2*d) (by simp[Y];omega)
 have ei:qD p'.1 d:=fun i hi=>by
  have h1:=ee i (by simp;omega)
  rwa[List.getElem_append_left hi,List.getElem_append_left (by omega)] at h1
 set d':=yg p'.1;obtain⟨eC,_,eo,eh⟩:=qa9 (w:=p'.1) (by omega)
 have eg:d'≤d:=eh d ec ei;obtain⟨r,ej⟩:=qbx ec (by omega) ei
 have eb:(r-1)*d'=d-d':=by
  calc
   (r-1)*d'=r*d'-1*d':=Nat.sub_mul r 1 d'
   _ = d'*r-d':=by rw[mul_comm r d',one_mul]
   _ = d-d':=by rw[←ej]
 have ey:p'.1[p'.1.length-d]'(by omega)=p'.2:=by
  have h1:=ee (p'.1.length-d) (by simp;omega)
  have h2:(p'.1++[p'.2])[p'.1.length-d+d]'(by simp;omega)=p'.2:=by
   rw[List.getElem_append_right (by omega)]
   simp[show p'.1.length-d+d-p'.1.length=0 by omega]
  rw[h2,List.getElem_append_left (by omega)] at h1;exact h1.symm
 have ez:p'.1[p'.1.length-d']'(by omega)=p'.2:=by
  rw[←ey];have eA:=qaM eo (r-1) (p'.1.length-d) (by rw[eb];omega)
  have er: ∀ u (hu:u<p'.1.length),u=p'.1.length-d' →
   p'.1[p'.1.length-d']'(by omega)=p'.1[u]'hu:=by rintro _ _ rfl;rfl
  exact(er _ (by rw[eb];omega) (by rw[eb];omega)).trans eA
 exact⟨ed,ZP eg en,by omega,ez⟩
private lemma qdd {X : Set (ℤ → Bool)} {μ : ZV (ℤ → Bool)} [XY μ] (eG : zo shift μ μ)
 {p : List Bool × Bool} {K MK L q d : ℕ}
 (hK : 1 ≤ K) (ee : 0 < MK) (el : 0 < q) (ek : 0 < d)
 (eJ : 16 * d ≤ q) (eI : p.1.length = q) (et : yg p.1 = d)
 (er : zi (X ∩ cylinder (p.1 ++ [p.2])))
 (ef : (q : ℝ) / 8 ≤ ((Finset.Ico L (q / 4)).card : ℝ))
 (eh : (1 : ℝ) / (8 * (K : ℝ)) ≤ (d : ℝ) * μ.real (X ∩ cylinder (p.1 ++ [p.2]))) :
 (1 : ℝ) / (32 * (K : ℝ) * (MK : ℝ) ^ 2) ≤ μ.real (⋃ i ∈ Finset.Ico L (q / 4),
   shiftInt (-(i : ℤ)) ⁻¹' (X ∩ cylinder (p.1 ++ [p.2]))) := by
 classical
 set I:=Finset.Ico L (q/4)
 let E:ℕ → Set (ℤ → Bool):=fun i=>shiftInt (-(i:ℤ)) ⁻¹' (X∩cylinder (p.1++[p.2]))
 let C:Set (ℤ → Bool):=⋃ i∈I,E i;have en: ∀ i,zi (E i) :=fun _=>er.preimage (qP _).measurable
 have ez:zi C:=measurableSet_biUnion _ (fun i _=>en i)
 set eb:ℝ:=(q:ℝ)/(2*(d:ℝ))
 have eD: ∀ y:ℤ → Bool,(∑ i∈I,(E i).indicator (fun _=>(1:ℝ)) y) ≤
   eb*C.indicator (fun _=>(1:ℝ)) y:=fun y=>by
  let Fy:=I.filter (fun i=>y∈E i)
  have ei:(∑ i∈I,(E i).indicator (fun _=>(1:ℝ)) y)=(Fy.card:ℝ):=by
   have he:(∑ i∈I,(E i).indicator (fun _=>(1:ℝ)) y) = ∑ i∈I,if y∈E i then (1:ℝ) else 0 :=
    Za rfl (fun i _=>by by_cases h:y∈E i <;> simp[h])
   rw[he,←Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw[ei];rcases Fy.eq_empty_or_nonempty with he | ex
  · rw[he,Finset.card_empty,Nat.cast_zero]
    exact YQ (by positivity) (indicator_nonneg (fun _ _=>zero_le_one) y)
  · set Y:=Fy.min' ex;have ed:Y∈Fy:=Finset.min'_mem Fy ex
    have eF:y∈C:=Set.mem_iUnion₂.mpr ⟨Y,(ZJ.mp ed).1,(ZJ.mp ed).2⟩;rw[Z3 eF,mul_one]
    have ec: ∀ i∈Fy,d∣(i-Y):=fun i hi=>by
     rcases eq_or_lt_of_le (Finset.min'_le Fy i hi) with ey | eM
     · rw[←ey,Nat.sub_self];exact dvd_zero d
     · have eB:shift^[i-Y] (shiftInt (-(i:ℤ)) y)=shiftInt (-(Y:ℤ)) y:=by rw[←qG,←yl];congr 1;omega
       have eA: ∀ u∈Fy,shiftInt (-(u:ℤ)) y∈cylinder p.1:=fun u hu ⟨v,hv⟩=>by
        have h1:shiftInt (-(u:ℤ)) y (0+(v:ℤ))=(p.1++[p.2])[v]'(by simp;omega) :=
         (ZJ.mp hu).2.2 ⟨v,by simp;omega⟩
        rwa[List.getElem_append_left hv] at h1
       have :=(zw.mp (ZJ.mp hi).1).2;have :=(zw.mp (ZJ.mp ed).1).1;rw[←et]
       exact qbx (by omega) (by omega) (qad (eA i hi) (eB.symm▸eA Y ed))
    have ej:Fy.card≤q/(4*d)+1:=by
     have es:Set.MapsTo (fun i=>(i-Y)/d) (Fy:Set ℕ)
      (↑(range (q/(4*d)+1)):Set ℕ):=fun i hi=>by
      rw[ZK,Z8,Vi,←Nat.div_div_eq_div_mul]
      exact Nat.div_le_div_right (ZP (Yt _ _) (zw.mp (ZJ.mp hi).1).2.le)
     have ew:InjOn (fun i=>(i-Y)/d) (Fy:Set ℕ):=fun a ha b hb he=>by
      have h1:=Nat.div_mul_cancel (ec a ha);have h2:=Nat.div_mul_cancel (ec b hb)
      have :=Finset.min'_le Fy a ha;have :=Finset.min'_le Fy b hb
      dsimp only at he;have :a-Y=b-Y:=by rw[←h1,he,h2]
      omega
     simpa only[ZM] using card_le_card_of_injOn _ es ew
    refine ZP (Zs.mpr ej) ?_
    have eC:4*d*(q/(4*d)+1)≤2*q:=by
     calc
      4*d*(q/(4*d)+1)=4*d*(q/(4*d))+4*d:=by ring
      _ ≤ q+4*d:=Ym (V7 q (4*d)) _
      _ ≤ 2*q:=by omega
    have eH:4*(d:ℝ)*((q/(4*d)+1:ℕ):ℝ)≤2*(q:ℝ):=by exact_mod_cast eC
    dsimp only[eb];rw[zG (by positivity)];linarith
 have eu:zn (fun _:ℤ → Bool=>(1:ℝ)) μ :=Zl (1:ℝ)
 have eg:=Zf
  (Y0 I (fun i _=>eu.indicator (en i)))
  ((eu.indicator ez).const_mul eb) eD
 rw[MeasureTheory.integral_finsetSum I (fun i _=>eu.indicator (en i)),Y2,
  Y3 _ ez,smul_eq_mul,mul_one] at eg
 have eo: ∀ i∈I,∫ y,(E i).indicator (fun _=>(1:ℝ)) y ∂μ =
  μ.real (X∩cylinder (p.1++[p.2])):=fun i _=>by
  rw[MeasureTheory.integral_indicator_const _ (en i),smul_eq_mul,mul_one,Zg,ye eG _ er,←Zg]
 rw[Za rfl eo,sum_const,nsmul_eq_mul] at eg
 have h1:((q:ℝ)/8) * μ.real (X∩cylinder (p.1++[p.2]))≤eb * μ.real C :=ZP (Zp ef Zh) eg
 have eL:(0:ℝ)<(d:ℝ):=Nat.cast_pos.mpr ek;have eK:(0:ℝ)<(q:ℝ):=Nat.cast_pos.mpr el
 have hm:=Zo h1 (show 0≤8*(d:ℝ)/(q:ℝ) by positivity)
 have e1:(8*(d:ℝ)/(q:ℝ))*((q:ℝ)/8 * μ.real (X∩cylinder (p.1++[p.2]))) =
  (d:ℝ) * μ.real (X∩cylinder (p.1++[p.2])):=by field_simp
 have e2:(8*(d:ℝ)/(q:ℝ))*(eb * μ.real C)=4 * μ.real C:=by dsimp only[eb];field_simp;ring
 have eE:(1:ℝ)/(32*(K:ℝ)) ≤ μ.real C:=by
  rw[zF (by positivity)]
  have h3:=(zF (show (0:ℝ)<8*(K:ℝ) by positivity)).mp eh
  have :(0:ℝ)<(K:ℝ):=Nat.cast_pos.mpr hK;nlinarith
 refine ZP (W9 (by positivity) ?_) eE
 have ev:(1:ℝ)≤(MK:ℝ)^2:=by have h0:(1:ℝ)≤(MK:ℝ):=Nat.one_le_cast.mpr ee;nlinarith only[h0]
 nlinarith only[ev,show (0:ℝ)<(K:ℝ) by positivity]
private lemma qc2 {X : Set (ℤ → Bool)} {μ : ZV (ℤ → Bool)} (hX : IsSubshift X) (hμ : Xj X μ)
 (cD : ∀ x : ℤ → Bool, μ {x} = 0)
 {K Nch MK L n₀ q : ℕ} (hK : 1 ≤ K) (oh : (8 * K + 1) ^ 2 = Nch)
 (cC : 1024 * K ^ 2 * (8 * K) ^ Nch = MK) (cg : 1024 ≤ MK)
 (cV : 1 ≤ L) (cz : 1 ≤ n₀)
 (oD : 512 * K * MK * (L + n₀ + 1) ≤ q)
 (cS : (qM X q).card ≤ 4 * K) (cP : Xq X q ≤ 4 * K * q) :
 ∃ t ≥ n₀, ∃ C : Set (ℤ → Bool),zi C ∧ (1 : ℝ) / (32 * (K : ℝ) * (MK : ℝ) ^ 2) ≤ μ.real C ∧
  ∀ v : List Bool, v.length = 2 * L + 1 → {y | OccursAt v y (-(L : ℤ))} ∩ C ⊆
    {y | OccursAt v y (-(L : ℤ))} ∩ shift^[t] ⁻¹' {y | OccursAt v y (-(L : ℤ))} := by
 classical
 have :=hμ.1;have ud:zo shift μ μ:=hμ.2.2
 have eo: ∀ k:ℤ,∀{E:Set (ℤ → Bool)},zi E → μ.real (shiftInt k ⁻¹' E) = μ.real E:=fun k _ hE=>by
  simp only[Zg,ye ud k hE]
 have eF: ∀ t:ℕ,∀{E:Set (ℤ → Bool)},zi E → μ.real (shift^[t] ⁻¹' E) = μ.real E:=fun t _ hE=>by
  simp only[Zg,(ud.iterate t).measure_preimage hE.nullMeasurableSet]
 have er:0<MK:=by omega
 have eB:0<q:=ZQ (by positivity) oD
 set η : ℝ:=(1:ℝ)/(32*(K:ℝ)*(MK:ℝ)^2)
 let eW:List Bool → Set (ℤ → Bool):=fun v=>{y | OccursAt v y (-(L:ℤ))}
 let S:Set (ℤ → Bool):=⋃ w∈qM X q,cylinder w;have eD:zi S :=measurableSet_biUnion _ (fun _ _=>q5 _)
 have ej: ∀ z:ℤ → Bool,z∈S↔extractWord z 0 q∈qM X q:=fun z=>by
  simp only[S,ZN,exists_prop]
  refine⟨fun ⟨w,hw,hz⟩=>?_,fun h =>⟨extractWord z 0 q,h,(qk _ z 0).mpr (by rw[qe])⟩⟩
  have o0:=(yx.mp (ZJ.mp hw).1).1;have e8:=(qk w z 0).mp hz;rw[o0] at e8;rwa[e8]
 let eb:List Bool × Bool → Set (ℤ → Bool):=fun p=>cylinder (p.1++[p.2])
 let R:Finset (List Bool × Bool):=(qM X q ×ˢ ({false,true}:Finset Bool)).filter
  (fun p=>∃ x∈X∩eb p,∃ t:ℕ,1≤t∧shift^[t] x∈S)
 have ua:R.card≤8*K:=by
  refine(Finset.card_filter_le _ _).trans ?_
  rw[card_product];have ov:({false,true}:Finset Bool).card=2:=by simp
  rw[ov];omega
 have eA: ∀ p∈R,p.1.length=q:=fun p hp =>(yx.mp (ZJ.mp (XI.mp (ZJ.mp hp).1).1).1).1
 have ex: ∀ p∈R,eb p⊆S:=fun p hp z hz =>Set.mem_iUnion₂.mpr ⟨p.1,(XI.mp (ZJ.mp hp).1).1,
   fun ⟨i,hi⟩=>by
    have h1:z (0+(i:ℤ))=(p.1++[p.2])[i]'(by simp;omega) :=hz ⟨i,by simp;omega⟩
    rwa[List.getElem_append_left hi] at h1⟩
 have eC: ∀ p∈R,∃ τ : ℕ,1 ≤ τ ∧ τ ≤ 5*K*q ∧
  (∀ x∈X∩eb p,shift^[τ] x∈S ∧ ∀ i:ℕ,1≤ i → i < τ → shift^[i] x∉S) ∧
  (∀ x∈X∩eb p,∀ y∈X∩eb p,∀ k<q + τ,x (k:ℤ)=y (k:ℤ)):=by
  intro p hp;obtain⟨eG,uh,eQ⟩:=(ZJ.mp hp).2;set τ:=Nat.find eQ;obtain⟨hτ1,hτS⟩:=YF eQ
  have hτ_min: ∀ i:ℕ,1≤ i → i < τ → shift^[i] eG∉S :=fun i eY el hS=>YG eQ el ⟨eY,hS⟩
  have hτ_le : τ ≤ 5*K*q:=by
   have h1 : τ ≤ Xq X q+1:=by
    by_contra cf;obtain⟨ew,_⟩:=qav hX ((hX.2.2 eG).mp uh.1) (fun i hi=>by
     rw[←iterate_succ_apply,←ej]
     exact hτ_min (i+1) (by omega) (by omega))
    have ol:=ew (τ - 1);rw[←iterate_succ_apply,show (τ - 1).succ = τ by omega,←ej] at ol
    exact ol hτS
   have cX:1≤K*q:=Yv hK eB;linarith
  have u8:=eA p hp;have uX: ∀ y∈X∩eb p,∀ k<q + τ,eG (k:ℤ)=y (k:ℤ):=fun y hy=>by
   have o6: ∀ k<q+1,eG (k:ℤ)=y (k:ℤ):=fun k hk=>by
    have hl:k<(p.1++[p.2]).length:=by simp[u8];omega
    rw[qJ uh.2 hl,qJ hy.2 hl]
   have o1:extractWord (shift eG) 0 q=extractWord (shift y) 0 q :=
    List.ext_getElem (by simp[qe]) (fun i eY _=>by
     rw[qe] at eY;simp only[qx _ 0 q i eY,zero_add,shift]
     simpa only[Nat.cast_add,Nat.cast_one] using o6 (i+1) (by omega))
   have oQ:=qbJ hX ((hX.2.2 eG).mp uh.1) ((hX.2.2 y).mp hy.1) o1 (τ - 1)
    (fun i hi=>by
     rw[←iterate_succ_apply,←ej]
     exact hτ_min (i+1) (by omega) (by omega))
   intro k hk;cases k with
   | zero=>exact o6 0 (by omega)
   | succ k =>
    simpa only[shift,Nat.cast_add,Nat.cast_one] using oQ k (by omega)
  have up: ∀ y∈X∩eb p,∀ i:ℕ,i ≤ τ →
   extractWord (shift^[i] eG) 0 q=extractWord (shift^[i] y) 0 q:=fun y hy i hi =>
   List.ext_getElem (by simp[qe]) (fun u o3 _=>by
    rw[qe] at o3;simp only[qx _ 0 q u o3,zero_add,qw]
    simpa only[Nat.cast_add] using uX y hy (u+i) (by omega))
  refine⟨τ,hτ1,hτ_le,fun y hy=>?_,fun x hx y hy k hk=>(uX x hx k hk).symm.trans (uX y hy k hk)⟩
  refine⟨(ej _).mpr (up y hy τ le_rfl▸(ej _).mp hτS),fun i eY el=>?_⟩
  rw[ej,←up y hy i el.le,←ej];exact hτ_min i eY el
 let τfn:List Bool × Bool → ℕ:=fun p=>if hp:p∈R then (eC p hp).choose else 1
 have hτ_spec: ∀ p (hp:p∈R),1 ≤ τfn p ∧ τfn p≤5*K*q ∧
  (∀ x∈X∩eb p,shift^[τfn p] x∈S ∧ ∀ i:ℕ,1≤ i → i < τfn p → shift^[i] x∉S) ∧
  (∀ x∈X∩eb p,∀ y∈X∩eb p,∀ k<q + τfn p,x (k:ℤ)=y (k:ℤ)) :=
  fun p hp=>by simpa only[τfn,dif_pos hp] using (eC p hp).choose_spec
 let eX:Set (ℤ → Bool):={z∈S | ∀ t:ℕ,1≤t → shift^[t] z∉S};have ur:zi eX:=by
  have e8:eX=S ∩ ⋂ t:ℕ,⋂ (_:1≤t),(shift^[t] ⁻¹' S)ᶜ:=by ext z;simp[eX]
  rw[e8];exact eD.inter (Xg (fun t =>Xg (fun _=>(eD.preimage (yC.iterate t)).compl)))
 have eH : μ eX=0:=qc1 ud eD;have eN:(X∩S)\eX ⊆ ⋃ p∈R,(X∩eb p):=fun z ⟨⟨hzX,hzS⟩,hzE⟩=>by
  have uF:∃ t:ℕ,1≤t∧shift^[t] z∈S:=by by_contra h;push Not at h;exact hzE ⟨hzS,h⟩
  let p:List Bool × Bool:=(extractWord z 0 q,z (q:ℤ))
  have uL:z∈X∩eb p:=⟨hzX,(qk _ z 0).mpr (by
   rw[show (p.1++[p.2]).length=q+1 by simp[p,qe],qau,zero_add])⟩
  have uZ:p∈R:=ZJ.mpr ⟨XI.mpr ⟨(ej z).mp hzS,by cases z (q:ℤ) <;> simp⟩,⟨z,uL,uF⟩⟩
  exact Set.mem_iUnion₂.mpr ⟨p,uZ,uL⟩
 have eh: ∀ p,zi (X∩eb p):=fun _ =>hX.1.measurableSet.inter (q5 _)
 have uy:∃ ef∈R,(1:ℝ)/(8*(K:ℝ))≤(τfn ef:ℝ) * μ.real (X∩eb ef) ∧
  (1:ℝ)/(64*(K:ℝ)^2*(q:ℝ)) ≤ μ.real (X∩eb ef):=by
  let Nb:Set (ℤ → Bool):={y∈X | ∀ i:ℕ,shiftInt (-(i:ℤ)) y∉S}
  let oM:Set (ℤ → Bool):=Nb ∪ ⋃ i:ℕ,shiftInt (-(i:ℤ)) ⁻¹' eX
  have uj : μ oM=0:=measure_union_null
   (qb7 hX ud cD q)
   (measure_iUnion_null (fun i=>by rw[ye ud (-(i:ℤ)) ur,eH]))
  have oS:X\oM ⊆ ⋃ p∈R,⋃ i∈range (τfn p),shiftInt (-(i:ℤ)) ⁻¹' (X∩eb p):=fun y ⟨eL,ui⟩=>by
   have uF:∃ i:ℕ,shiftInt (-(i:ℤ)) y∈S:=by by_contra h;push Not at h;exact ui (Or.inl ⟨eL,h⟩)
   set i:=Nat.find uF
   have og:shiftInt (-(i:ℤ)) y∈(X∩S)\eX :=⟨⟨yD hX (-(i:ℤ)) eL,YF uF⟩,
     fun h=>ui (Or.inr (ZN.mpr ⟨i,h⟩))⟩
   obtain⟨p,uZ,uL⟩:=Set.mem_iUnion₂.mp (eN og);have oT:i < τfn p:=by
    by_contra c2;have h1:=((hτ_spec p uZ).2.2.1 _ uL).1
    rw[←qG,←yl,show (τfn p:ℤ) + -(i:ℤ) = -((i - τfn p:ℕ):ℤ) by omega] at h1
    exact YG uF (show i - τfn p< i by have :=(hτ_spec p uZ).1;omega) h1
   exact Set.mem_iUnion₂.mpr ⟨p,uZ,Set.mem_iUnion₂.mpr ⟨i,Z8.mpr oT,uL⟩⟩
  have ou:(1:ℝ) ≤ ∑ p∈R,(τfn p:ℝ) * μ.real (X∩eb p):=by
   have cL : μ.real (X\oM)=1:=by
    simp only[MeasureTheory.measureReal_def,MeasureTheory.measure_sdiff_null uj,hμ.2.1,toReal_one]
   rw[←cL];refine(Zj oS (ZW μ _)).trans ((Y8 _ _).trans (Zb fun p _=>?_))
   refine(Y8 _ _).trans ?_
   simp only[eo _ (eh p),sum_const,ZM,nsmul_eq_mul];exact le_rfl
  obtain⟨ef,eu,hp₀_lb⟩:∃ ef∈R,(1:ℝ)/(8*(K:ℝ))≤(τfn ef:ℝ) * μ.real (X∩eb ef):=by
   by_contra ew;push Not at ew;rcases R.eq_empty_or_nonempty with he | oE
   · simp only[he,Finset.sum_empty] at ou;linarith
   · have el:=sum_lt_sum_of_nonempty oE ew;rw[sum_const,nsmul_eq_mul] at el
     have oF:(R.card:ℝ)≤8*(K:ℝ):=by exact_mod_cast ua
     have o2:(R.card:ℝ)*(1/(8*(K:ℝ)))≤1:=by rw[mul_one_div];exact(div_le_one (by positivity)).mpr oF
     linarith
  refine⟨ef,eu,hp₀_lb,?_⟩
  have hτu:(τfn ef:ℝ)≤5*(K:ℝ)*(q:ℝ):=by exact_mod_cast (hτ_spec ef eu).2.1
  have h5:(1:ℝ)/(8*(K:ℝ))≤(5*(K:ℝ)*(q:ℝ)) * μ.real (X∩eb ef) :=ZP hp₀_lb (Zp hτu Zh)
  have ck:(1:ℝ)/(40*(K:ℝ)^2*(q:ℝ)) ≤ μ.real (X∩eb ef):=by
   rw[zF (by positivity)]
   have cW:=Zo h5 (show (0:ℝ)≤8*(K:ℝ) by positivity)
   have cU:(K:ℝ)≠0:=(Nat.cast_pos.mpr hK).ne';have cQ:8*(K:ℝ)*(1/(8*(K:ℝ)))=1:=by field_simp
   linarith
  have oU:(0:ℝ)<(K:ℝ)^2*(q:ℝ):=by positivity
  exact ZP (W9 (by positivity) (by linarith)) ck
 obtain⟨ef,eu,eZ,e3⟩:=uy
 have ek: ∀(p:List Bool × Bool) (A:Set (ℤ → Bool)) (T:ℕ),p∈R → zi A → A⊆X∩shift^[T] ⁻¹' eb p →
  ∃ p'∈R,μ.real A/(8*(K:ℝ)) ≤ μ.real (A∩shift^[T + τfn p] ⁻¹' eb p'):=by
  intro p A T hp _ oA;let E':Set (ℤ → Bool):=shift^[T + τfn p] ⁻¹' eX;have uw : μ E'=0:=by
   rw[(ud.iterate _).measure_preimage ur.nullMeasurableSet,eH]
  have eV:A\E' ⊆ ⋃ p'∈R,(A∩shift^[T + τfn p] ⁻¹' eb p'):=fun y ⟨hyA,hyE⟩=>by
   obtain⟨eL,ui⟩:=oA hyA;have o5:shift^[T + τfn p] y∈S:=by
    rw[add_comm,iterate_add_apply];exact((hτ_spec p hp).2.2.1 _ ⟨qO hX eL T,ui⟩).1
   obtain⟨p',e0,o7⟩:=Set.mem_iUnion₂.mp (eN ⟨⟨qO hX eL (T + τfn p),o5⟩,hyE⟩)
   exact Set.mem_iUnion₂.mpr ⟨p',e0,hyA,o7.2⟩
  have cO : μ.real A ≤ ∑ p'∈R,μ.real (A∩shift^[T + τfn p] ⁻¹' eb p'):=by
   have cr : μ.real (A\E') = μ.real A:=by simp only[Zg,W1 uw]
   rw[←cr];exact(Zj eV (ZW μ _)).trans (Y8 _ _)
  by_contra ew;push Not at ew;have el:=sum_lt_sum_of_nonempty ⟨p,hp⟩ ew
  rw[sum_const,nsmul_eq_mul] at el;have oF:(R.card:ℝ)≤8*(K:ℝ):=by exact_mod_cast ua
  have o2:(R.card:ℝ)*(μ.real A/(8*(K:ℝ))) ≤ μ.real A:=by
   rw[←mul_div_assoc];rw[zF (by positivity),mul_comm (μ.real A)]
   exact Zp oF Zh
  linarith
 let ch:ℕ → (List Bool × Bool) × Set (ℤ → Bool) × ℕ:=fun k =>Nat.rec (ef,X∩eb ef,0) (fun _ st =>
   if h:st.1∈R∧zi st.2.1∧st.2.1⊆X∩shift^[st.2.2] ⁻¹' eb st.1 then
    let p':=(ek st.1 st.2.1 st.2.2 h.1 h.2.1 h.2.2).choose
    (p',st.2.1∩shift^[st.2.2 + τfn st.1] ⁻¹' eb p',st.2.2 + τfn st.1)
   else st) k
 let Y:ℕ → List Bool × Bool:=fun k=>(ch k).1
 let ee:ℕ → Set (ℤ → Bool):=fun k=>(ch k).2.1
 let ed:ℕ → ℕ:=fun k=>(ch k).2.2
 have ec: ∀ k:ℕ,Y k∈R∧zi (ee k)∧ee k⊆X∩shift^[ed k] ⁻¹' eb (Y k) ∧
  μ.real (X∩eb ef)/(8*(K:ℝ))^k ≤ μ.real (ee k) ∧
  (∀ j≤k,ee k⊆ee j) ∧
  ed (k+1)=ed k + τfn (Y k):=by
  intro k;induction k with
  | zero =>
   have h0:Y 0∈R∧zi (ee 0)∧ee 0⊆X∩shift^[ed 0] ⁻¹' eb (Y 0) :=⟨eu,eh ef,fun _ h=>h⟩
   refine⟨h0.1,h0.2.1,h0.2.2,by simp[ee,ch],fun j hj=>by
    rcases Nat.eq_zero_of_le_zero hj with rfl;exact Set.Subset.rfl,?_⟩
   have cJ:ch 1=(let p':=(ek _ _ _ h0.1 h0.2.1 h0.2.2).choose
    (p',ee 0∩shift^[ed 0 + τfn (Y 0)] ⁻¹' eb p',ed 0 + τfn (Y 0))) :=
    dif_pos h0
   change (ch 1).2.2=_;rw[cJ]
  | succ k ih =>
   have hk:(ch k).1∈R∧zi (ch k).2.1∧(ch k).2.1⊆X∩shift^[(ch k).2.2] ⁻¹' eb (ch k).1 :=
    ⟨ih.1,ih.2.1,ih.2.2.1⟩
   have uO:ch (k+1)=(let p':=(ek _ _ _ hk.1 hk.2.1 hk.2.2).choose
     (p',ee k∩shift^[ed k + τfn (Y k)] ⁻¹' eb p',ed k + τfn (Y k))):=dif_pos hk
   obtain⟨cb,od⟩:=(ek _ _ _ hk.1 hk.2.1 hk.2.2).choose_spec
   have o9:Y (k+1)∈R:=by dsimp only[Y];rw[uO];exact cb
   have oY:zi (ee (k+1)):=by
    dsimp only[ee];rw[uO];exact ih.2.1.inter ((q5 _).preimage (yC.iterate _))
   have uN:ee (k+1)⊆X∩shift^[ed (k+1)] ⁻¹' eb (Y (k+1)):=by
    intro y hy;dsimp only[ee,ed,Y] at hy ⊢;rw[uO] at hy ⊢;exact⟨(ih.2.2.1 hy.1).1,hy.2⟩
   have oO : μ.real (X∩eb ef)/(8*(K:ℝ))^(k+1) ≤ μ.real (ee (k+1)):=by
    dsimp only[ee];rw[uO,pow_succ,←div_div];exact ZP (Zn ih.2.2.2.1 (by positivity)) od
   have oB: ∀ j≤k+1,ee (k+1)⊆ee j:=fun j hj=>by
    rcases eq_or_lt_of_le hj with rfl | el
    · exact Set.Subset.rfl
    · refine Set.Subset.trans ?_ (ih.2.2.2.2.1 j (by omega))
      intro y hy;dsimp only[ee] at hy;rw[uO] at hy;exact hy.1
   have ob:(ch (k+1)).1∈R∧zi (ch (k+1)).2.1 ∧
    (ch (k+1)).2.1⊆X∩shift^[(ch (k+1)).2.2] ⁻¹' eb (ch (k+1)).1 :=
    ⟨o9,oY,uN⟩
   exact⟨o9,oY,uN,oO,oB,by
    have ov:ch (k+2)=(let p':=(ek _ _ _ ob.1 ob.2.1 ob.2.2).choose
     (p',ee (k+1)∩shift^[ed (k+1) + τfn (Y (k+1))] ⁻¹' eb p',ed (k+1) + τfn (Y (k+1)))):=dif_pos ob
    change (ch (k+2)).2.2=_;rw[ov]⟩
 have eU: ∀ k≤Nch,(16:ℝ)/((MK:ℝ)*(q:ℝ)) ≤ μ.real (ee k):=fun k hk=>by
  refine ZP ?_ (ec k).2.2.2.1
  have o8:(8*(K:ℝ))^k≤(8*(K:ℝ))^Nch :=WL (by have :(1:ℝ)≤(K:ℝ):=Nat.one_le_cast.mpr hK;linarith) hk
  have h1:(1:ℝ)/(64*(K:ℝ)^2*(q:ℝ))/(8*(K:ℝ))^Nch ≤ μ.real (X∩eb ef)/(8*(K:ℝ))^k :=
   ZP (W8 (by positivity) (by positivity) o8) (Zn e3 (by positivity))
  have e8:(16:ℝ)/((MK:ℝ)*(q:ℝ))=(1:ℝ)/(64*(K:ℝ)^2*(q:ℝ))/(8*(K:ℝ))^Nch:=by
   have uU:(MK:ℝ)=1024*(K:ℝ)^2*(8*(K:ℝ))^Nch:=by rw[←cC];push_cast;ring
   rw[uU,div_div];field_simp;ring
  rwa[e8]
 have uA: ∀{a b:ℕ},a<b → ed a + τfn (Y a)≤ed b:=by
  intro a b eK;induction b with
  | zero=>omega
  | succ b ih =>
   rw[(ec b).2.2.2.2.2];rcases eq_or_lt_of_le (Vi.mp eK) with rfl | el
   · exact le_rfl
   · exact ZP (ih el) (Nat.le_add_right _ _)
 have oe: ∀ a b:ℕ,a≤b → ed b=ed a + ∑ u∈Finset.Ico a b,τfn (Y u):=fun a b eK=>by
  induction b with
  | zero=>rcases Nat.eq_zero_of_le_zero eK with rfl;simp
  | succ b ih =>
   rcases eq_or_lt_of_le eK with rfl | el
   · simp
   · rw[(ec b).2.2.2.2.2,ih (by omega),sum_Ico_succ_top (by omega),add_assoc]
 have ci:512*(L+n₀+1)≤q:=by
  have :1≤K*MK:=Yv hK er
  calc
   512*(L+n₀+1)=512*1*(L+n₀+1):=by ring
   _ ≤ 512*(K*MK)*(L+n₀+1) :=Z2 _ (Z1 512 this)
   _ = 512*K*MK*(L+n₀+1):=by ring
   _ ≤ q:=oD
 by_cases eJ:∃ k<Nch,qcS q MK (Y k)
 · set j:=Nat.find eJ;obtain⟨uE,et,ug,oq,uk⟩:=YF eJ
   have uo: ∀ k<j,¬qcS q MK (Y k):=fun k hk =>not_and.mp (YG eJ hk) (lt_trans hk uE)
   set p:=Y j;set d:=yg p.1;obtain⟨en,oc,cc,_⟩:=qa9 (w:=p.1) (by omega)
   have oi:16*d≤q:=by
    have h1:=Z1 (16*MK) ug;have h2:=V7 q (16*MK);have h3:16*d≤16*MK*d:=by
     calc
      16*d=16*1*d:=by ring
      _ ≤ 16*MK*d:=Z2 d (Z1 16 (by omega))
    omega
   have oG:qD (p.1++[p.2]) d:=qdh en oc cc uk;set s:ℕ:=n₀/d+1;set t:ℕ:=s*d
   have eT:n₀≤t:=YT (by
    rw[show t=d*s by dsimp only[t];ring];exact Nat.lt_mul_div_succ n₀ en)
   have oJ:t≤n₀+d:=by
    have h1:n₀/d*d≤n₀:=Nat.div_mul_le_self n₀ d;have h2:t=n₀/d*d+d:=by dsimp only[t,s];ring
    omega
   have ey: ∀ i∈Finset.Ico L (q/4),∀{y:ℤ → Bool},shiftInt (-(i:ℤ)) y∈cylinder p.1 →
    ∀ v:List Bool,v.length=2*L+1 → y∈eW v → shift^[t] y∈eW v:=by
    intro i hi y hz v hv hyv ⟨u,hu⟩;obtain⟨eY,co⟩:=zw.mp hi
    have ei:y (-(L:ℤ)+(u:ℤ))=v[u]:=hyv ⟨u,hu⟩;rw[←ei];change (shift^[t] y) (-(L:ℤ)+(u:ℤ))=_;rw[qw]
    set k:ℕ:=(-(L:ℤ)+(u:ℤ)+(i:ℤ)).toNat;have oV:k+s*d<p.1.length:=by have :s*d≤n₀+d:=oJ;omega
    have os:=qJ hz (show k<p.1.length by omega)
    have oI:=qJ hz oV;dsimp only[shiftInt] at os oI;have cl:(k:ℤ) + -(i:ℤ) = -(L:ℤ)+(u:ℤ):=by omega
    have cH:((k+s*d:ℕ):ℤ) + -(i:ℤ) = -(L:ℤ)+(u:ℤ)+(t:ℤ):=by change ((k+t:ℕ):ℤ) + -(i:ℤ)=_;omega
    rw[cl] at os;rw[cH] at oI;rw[oI,os];exact qaM cc s k oV
   have e4:(q:ℝ)/8≤((Finset.Ico L (q/4)).card:ℝ):=by
    rw[Nat.card_Ico];have hr:(q:ℝ)≤8*((q/4-L:ℕ):ℝ):=by exact_mod_cast (show q≤8*(q/4-L) by omega)
    linarith
   have eM: ∀(Z:Set (ℤ → Bool)),zi Z → Z⊆eb p → (16:ℝ)/((MK:ℝ)*(q:ℝ)) ≤ μ.real Z →
    (∀ ul∈Z,∀ uq∈Z,∀ r:ℕ,1≤r → r*d<q/4 → shift^[r*d] uq≠ul) →
    ∃ t'≥n₀,∃ C:Set (ℤ → Bool),zi C ∧ η ≤ μ.real C ∧ ∀ v:List Bool,v.length=2*L+1 →
      eW v∩C⊆eW v∩shift^[t'] ⁻¹' eW v:=by
    intro Z e7 oP e9 ow;let C:Set (ℤ → Bool):=⋃ i∈Finset.Ico L (q/4),shiftInt (-(i:ℤ)) ⁻¹' Z
    have uS:zi C:=measurableSet_biUnion _ (fun _ _=>e7.preimage (qP _).measurable)
    have op: ∀ a b,a∈Finset.Ico L (q/4) → b∈Finset.Ico L (q/4) → a<b →
     Disjoint (shiftInt (-(a:ℤ)) ⁻¹' Z) (shiftInt (-(b:ℤ)) ⁻¹' Z):=by
     intro a b cF cv el;refine X1.mpr (fun y ce oX=>?_)
     obtain⟨cZ,_⟩:=zw.mp cF;obtain⟨_,cY⟩:=zw.mp cv;set m:=b-a
     have eR:shift^[m] (shiftInt (-(b:ℤ)) y)=shiftInt (-(a:ℤ)) y:=by rw[←qG,←yl];congr 1;omega
     have uz: ∀ z∈Z,z∈cylinder p.1:=fun z hz ⟨u,hu⟩=>by
      have h1:z (0+(u:ℤ))=(p.1++[p.2])[u]'(by simp;omega) :=oP hz ⟨u,by simp;omega⟩
      rwa[List.getElem_append_left hu] at h1
     have o4:d∣m:=qbx (by omega) (by omega) (qad (uz _ oX) (eR.symm▸uz _ ce))
     obtain⟨r,ub⟩:=o4;rw[mul_comm] at ub;have uK:1≤r:=by
      rcases r with _ | r
      · simp at ub;omega
      · omega
     exact ow _ ce _ oX r uK (by omega) (ub▸eR)
    have ue:(Finset.Ico L (q/4):Set ℕ).PairwiseDisjoint
     (fun i=>shiftInt (-(i:ℤ)) ⁻¹' Z):=fun a ha b hb eK =>
     (lt_or_gt_of_ne eK).elim (op a b ha hb) (fun h=>(op b a hb ha h).symm)
    have oz : μ.real C=((Finset.Ico L (q/4)).card:ℝ) * μ.real Z:=by
     rw[measureReal_biUnion_finset ue (fun _ _=>e7.preimage (qP _).measurable)]
     simp only[eo _ e7,sum_const,nsmul_eq_mul]
    have eE : η ≤ μ.real C:=by
     have h2:(2:ℝ)/(MK:ℝ) ≤ μ.real C:=by
      rw[oz]
      calc
       (2:ℝ)/(MK:ℝ)
         = ((q:ℝ)/8)*((16:ℝ)/((MK:ℝ)*(q:ℝ))):=by
          have :=(Nat.cast_pos (α:=ℝ).mpr eB).ne';have :=(Nat.cast_pos (α:=ℝ).mpr er).ne'
          field_simp;ring
       _ ≤ ((Finset.Ico L (q/4)).card:ℝ) * μ.real Z :=
        mul_le_mul e4 e9 (by positivity) (by positivity)
     refine ZP ?_ h2
     dsimp only[η];rw[zp (by positivity) (by positivity)]
     have cp:(1:ℝ)≤(K:ℝ):=by exact_mod_cast hK
     have uU:(1:ℝ)≤(MK:ℝ):=by exact_mod_cast er
     nlinarith only[cp,uU]
    refine⟨t,eT,C,uS,eE,fun v hv y ⟨hyv,hyC⟩=>⟨hyv,?_⟩⟩
    obtain⟨i,hi,uf⟩:=Set.mem_iUnion₂.mp hyC;have uz:shiftInt (-(i:ℤ)) y∈cylinder p.1:=fun ⟨u,hu⟩=>by
     have h1:shiftInt (-(i:ℤ)) y (0+(u:ℤ))=(p.1++[p.2])[u]'(by simp;omega) :=
      oP uf ⟨u,by simp;omega⟩
     rwa[List.getElem_append_left hu] at h1
    exact ey i hi uz v hv hyv
   by_cases oN:j=0
   · by_cases hτd : τfn ef≤d
     · have uc:p=ef:=by dsimp only[p];rw[oN];rfl
       have uQ:(1:ℝ)/(8*(K:ℝ))≤(d:ℝ) * μ.real (X∩eb p):=by rw[uc];exact ZP eZ (Zp (Zs.mpr hτd) Zh)
       let C:Set (ℤ → Bool) :=⋃ i∈Finset.Ico L (q/4),shiftInt (-(i:ℤ)) ⁻¹' (X∩eb p)
       have uS:zi C:=measurableSet_biUnion _ (fun _ _=>(eh p).preimage (qP _).measurable)
       have eE : η ≤ μ.real C:=qdd ud hK er eB en oi et rfl (eh p) e4 uQ
       refine⟨t,eT,C,uS,eE,fun v hv y ⟨hyv,hyC⟩=>⟨hyv,?_⟩⟩
       obtain⟨i,hi,uf⟩:=Set.mem_iUnion₂.mp hyC
       have uz:shiftInt (-(i:ℤ)) y∈cylinder p.1:=fun ⟨u,hu⟩=>by
        have h1:shiftInt (-(i:ℤ)) y (0+(u:ℤ))=(p.1++[p.2])[u]'(by simp;omega) :=
         uf.2 ⟨u,by simp;omega⟩
        rwa[List.getElem_append_left hu] at h1
       exact ey i hi uz v hv hyv
     · let Z:Set (ℤ → Bool):=(X∩eb p)\(shift^[d] ⁻¹' eb p)
       have e7:zi Z:=(eh p).diff ((q5 _).preimage (yC.iterate d));have eV:X∩eb ef⊆Z:=fun x hx=>by
        have uc:p=ef:=by dsimp only[p];rw[oN];rfl
        dsimp only[Z];rw[uc];exact⟨hx,fun cK =>
         ((hτ_spec ef eu).2.2.1 x hx).2 d en (by omega) (ex ef eu cK)⟩
       have e9:(16:ℝ)/((MK:ℝ)*(q:ℝ)) ≤ μ.real Z :=ZP (eU 0 (Nat.zero_le _)) (Zj eV (ZW μ _))
       refine eM Z e7 (fun _ h=>h.1.2) e9 (fun ul eS uq eP r uK cq eR=>?_)
       have eI:=qcG en (by simp[et];omega)
        oG eP.1.2 (eR.symm▸eS.1.2) 1
        (by simpa only[one_mul] using Z2 d uK)
       rw[one_mul] at eI;exact eP.2 eI
   · let Z:Set (ℤ → Bool):=(X∩eb p)\(shiftInt (-(d:ℤ)) ⁻¹' eb p)
     have e7:zi Z:=(eh p).diff ((q5 _).preimage (qP _).measurable)
     have eV:ee j⊆shift^[ed j] ⁻¹' Z:=fun y hy=>by
      set j':=j-1;have cn:y∈ee j':=(ec j).2.2.2.2.1 j' (by omega:j'≤j) hy
      obtain⟨eL,uP⟩:=(ec j').2.2.1 cn;obtain⟨_,ui⟩:=(ec j).2.2.1 hy
      have cs:ed j=ed j' + τfn (Y j'):=by rw[show j=j'+1 by omega];exact(ec j').2.2.2.2.2
      set x:=shift^[ed j'] y;set τ':=τfn (Y j');have e0:Y j'∈R:=(ec j').1
      have cG:x∈X:=qO hX eL (ed j');have uH:shift^[ed j] y=shift^[τ'] x:=by
       rw[cs,add_comm,iterate_add_apply]
      refine⟨⟨qO hX eL (ed j),ui⟩,fun ei=>?_⟩
      obtain⟨hτ'1,_,hτ'cI,_⟩:=hτ_spec (Y j') e0;rcases WC d τ' with el | e8 | cf
      · have uW:shiftInt (-(d:ℤ)) (shift^[ed j] y)=shift^[τ'-d] x:=by
         rw[uH,←qG,←qG,←yl];congr 1;omega
        change shiftInt (-(d:ℤ)) (shift^[ed j] y)∈eb p at ei;rw[uW] at ei
        exact(hτ'cI x ⟨cG,uP⟩).2 (τ'-d) (by omega) (by omega) (ex p (ec j).1 ei)
      · have uW:shiftInt (-(d:ℤ)) (shift^[ed j] y)=x:=by rw[uH,e8,←qG,←yl,neg_add_cancel,qbI]
        change shiftInt (-(d:ℤ)) (shift^[ed j] y)∈eb p at ei;rw[uW] at ei
        have ot:(Y j').1.length=q:=eA _ e0;have uM:(Y j').1++[(Y j').2]=p.1++[p.2]:=by
         have h1:=(qk _ x 0).mp uP;have h2:=(qk _ x 0).mp ei
         rw[show ((Y j').1++[(Y j').2]).length=q+1 by simp[ot]] at h1
         rw[show (p.1++[p.2]).length=q+1 by simp[et]] at h2
         exact h1.symm.trans h2
        have ca:Y j'=p:=Prod.ext (List.append_inj_left' uM rfl)
         (by simpa using List.append_inj_right' uM rfl)
        exact uo j' (by omega) (ca.symm▸⟨et,ug,oq,uk⟩)
      · exact uo j' (by omega) (qcH et (eA _ e0) en ug oi oG hτ'1 cf uH uP ui ei)
     have e9:(16:ℝ)/((MK:ℝ)*(q:ℝ)) ≤ μ.real Z:=by
      rw[←eF (ed j) e7];exact ZP (eU j uE.le) (Zj eV (ZW μ _))
     refine eM Z e7 (fun _ h=>h.1.2) e9 (fun ul eS uq eP r uK cq eR=>?_)
     have eI:=qcG en (by simp[et];omega) oG eP.1.2 (eR.symm▸eS.1.2) (r-1) (Z2 d (Yt r 1))
     have cE:(r-1)*d+d=r*d:=by
      calc
       (r-1)*d+d=r*d-d+d:=by rw[Nat.sub_mul,one_mul]
       _ = r*d:=Z0 (le_mul_of_one_le_left (Nat.zero_le d) uK)
     have oa:shift^[(r-1)*d] uq=shiftInt (-(d:ℤ)) ul:=by rw[←eR,←qG,←qG,←yl];congr 1;omega
     rw[oa] at eI;exact eS.2 eI
 · push Not at eJ
   have ez: ∀ m∈range (8*K+1),∃ u∈Finset.Ico (m*(8*K+1)) ((m+1)*(8*K+1)),
     q<128*K*MK * τfn (Y u):=fun m hm=>by
    set ev:=m*(8*K+1);have cR:ev+(8*K+1)≤Nch:=by
     rw[←oh];have h0:=Z8.mp hm;dsimp only[ev];nlinarith only[h0]
    have oC:Set.MapsTo Y (Finset.Ico ev (ev+(8*K+1)):Set ℕ)
     (R:Set (List Bool × Bool)):=fun k _=>(ec k).1
    obtain⟨a,ha,b,hb,eK,um⟩:=V9 (by rw[Nat.card_Ico];omega) oC
    obtain⟨j₁,j₂,hj₁I,hj₂I,el,hp12⟩ :
     ∃ j₁ j₂,j₁∈Finset.Ico ev (ev+(8*K+1))∧j₂∈Finset.Ico ev (ev+(8*K+1))∧j₁<j₂∧Y j₁=Y j₂ :=
     (lt_or_gt_of_ne eK).elim (fun h=>⟨a,b,ha,hb,h,um⟩) (fun h=>⟨b,a,hb,ha,h,um.symm⟩)
    set tc:=∑ u∈Finset.Ico j₁ j₂,τfn (Y u);have uD:0<tc:=by
     have h1 : τfn (Y j₁)≤tc :=zb (f:=fun u=>τfn (Y u)) (fun _ _=>Nat.zero_le _)
      (Finset.left_mem_Ico.mpr el)
     have :=(hτ_spec (Y j₁) (ec j₁).1).1;omega
    have eO:j₂<Nch:=by have :=(zw.mp hj₂I).2;omega
    have oW:(ee j₂).Nonempty:=by
     by_contra he;rw[Set.not_nonempty_iff_eq_empty] at he;have h1:=eU j₂ eO.le
     rw[he,measureReal_empty] at h1;linarith [show (0:ℝ)<16/((MK:ℝ)*(q:ℝ)) by positivity]
    obtain⟨cM,uB⟩:=oW
    have cm:q<16*MK*tc :=qb2 (by omega) (eA _ (ec j₁).1) uD
      (eJ j₁ (lt_trans el eO))
      (((ec j₁).2.2.1 ((ec j₂).2.2.2.2.1 j₁ el.le uB)).2)
      (by
       rw[←iterate_add_apply,add_comm,←oe j₁ j₂ el.le,hp12]
       exact((ec j₂).2.2.1 uB).2)
    obtain⟨u,huI,hu_ge⟩:∃ u∈Finset.Ico j₁ j₂,tc≤8*K * τfn (Y u):=by
     by_contra ew;push Not at ew;have uR:=sum_lt_sum_of_nonempty (Finset.nonempty_Ico.mpr el) ew
     rw[←Finset.mul_sum,sum_const,Nat.card_Ico,smul_eq_mul] at uR
     have oH:(j₂-j₁)*tc≤8*K*tc:=Z2 tc (by
      have :=(zw.mp hj₁I).1;have :=(zw.mp hj₂I).2;omega)
     exact(ZQ uR oH).false
    refine⟨u,zw.mpr ?_,?_⟩
    · have :=(zw.mp hj₁I).1;have :=(zw.mp hj₂I).2;have :=zw.mp huI
      have c1:(m+1)*(8*K+1)=ev+(8*K+1):=by dsimp only[ev];ring
      omega
    · calc q<16*MK*tc:=cm
       _ ≤ 16*MK*(8*K * τfn (Y u)):=Z1 _ hu_ge
       _ = 128*K*MK * τfn (Y u):=by ring
   choose cu ut uC using fun m (hm:m∈range (8*K+1)) =>ez m hm
   let u':ℕ → ℕ:=fun m=>if hm:m∈range (8*K+1) then cu m hm else 0
   obtain⟨oj,uG,oo,uI,oK,un⟩:=V9
    (f:=fun m=>Y (u' m)) (s:=range (8*K+1)) (t:=R)
    (by rw[ZM];omega) (fun m _=>(ec (u' m)).1)
   obtain⟨a,b,ha,hb,eK,um⟩:∃ a b,a∈range (8*K+1)∧b∈range (8*K+1)∧a<b∧Y (u' a)=Y (u' b) :=
    (lt_or_gt_of_ne oK).elim (fun h=>⟨oj,oo,uG,uI,h,un⟩) (fun h=>⟨oo,oj,uI,uG,h,un.symm⟩)
   set eg:=u' a;set es:=u' b;have u6:eg∈Finset.Ico (a*(8*K+1)) ((a+1)*(8*K+1)):=by
    simpa only[eg,u',dif_pos ha] using ut a ha
   have uu:es∈Finset.Ico (b*(8*K+1)) ((b+1)*(8*K+1)):=by simpa only[es,u',dif_pos hb] using ut b hb
   have uV:eg<es:=ZQ (zw.mp u6).2 (ZP (Z2 _ eK) (zw.mp uu).1)
   have ux:es<Nch:=ZQ (zw.mp uu).2 (by rw[←oh];have h0:=Z8.mp hb;nlinarith only[h0])
   set τu:=τfn (Y eg);have hτu_long:q<128*K*MK * τu:=by
    simpa only[τu,eg,u',dif_pos ha] using uC a ha
   have hτu_4:4*(L+n₀+1) ≤ τu:=by
    have h1:128*K*MK*(4*(L+n₀+1))<128*K*MK * τu:=by
     calc
      128*K*MK*(4*(L+n₀+1))=512*K*MK*(L+n₀+1):=by ring
      _ ≤ q:=oD
      _ < 128*K*MK * τu:=hτu_long
    exact YT (Nat.lt_of_mul_lt_mul_left h1)
   set t:=ed es-ed eg;have cN:ed eg + τu≤ed es:=uA uV;have eT:n₀≤t:=by omega
   let D:Set (ℤ → Bool):=X∩eb (Y eg)∩shift^[t] ⁻¹' eb (Y eg)
   have u9:zi D:=(eh (Y eg)).inter ((q5 _).preimage (yC.iterate t))
   have u7:ee es⊆shift^[ed eg] ⁻¹' D:=fun y hy=>by
    obtain⟨eL,oR⟩:=(ec eg).2.2.1 ((ec es).2.2.2.2.1 eg uV.le hy);refine⟨⟨qO hX eL (ed eg),oR⟩,?_⟩
    change shift^[t] (shift^[ed eg] y)∈eb (Y eg)
    rw[←iterate_add_apply,show t+ed eg=ed es by omega,um]
    exact((ec es).2.2.1 hy).2
   have oy:(16:ℝ)/((MK:ℝ)*(q:ℝ)) ≤ μ.real D:=by
    rw[←eF (ed eg) u9];exact ZP (eU es ux.le) (Zj u7 (ZW μ _))
   set I:=Finset.Ico L (τu-L);let C:Set (ℤ → Bool):=⋃ i∈I,shiftInt (-(i:ℤ)) ⁻¹' D
   have uS:zi C:=measurableSet_biUnion _ (fun _ _=>u9.preimage (qP _).measurable)
   have uT: ∀ c d',c∈I → d'∈I → c<d' →
    Disjoint (shiftInt (-(c:ℤ)) ⁻¹' D) (shiftInt (-(d':ℤ)) ⁻¹' D):=by
    intro c d' _ cj c0;refine X1.mpr (fun y ct cw=>?_)
    have eR:shift^[d'-c] (shiftInt (-(d':ℤ)) y)=shiftInt (-(c:ℤ)) y:=by rw[←qG,←yl];congr 1;omega
    have cT:d' < τu:=ZQ (zw.mp cj).2 (Yt _ _)
    exact((hτ_spec (Y eg) (ec eg).1).2.2.1 _ cw.1).2 (d'-c)
     (by omega) (by omega) (ex (Y eg) (ec eg).1 (eR.symm▸ct.1.2))
   have ue:(I:Set ℕ).PairwiseDisjoint (fun i=>shiftInt (-(i:ℤ)) ⁻¹' D) :=
    fun ok uJ om uY oE=>(lt_or_gt_of_ne oE).elim (uT ok om uJ uY) (fun h=>(uT om ok uY uJ h).symm)
   have eE : η ≤ μ.real C:=by
    rw[measureReal_biUnion_finset ue (fun _ _=>u9.preimage (qP _).measurable)]
    simp only[eo _ u9,sum_const,nsmul_eq_mul];have ox:(q:ℝ)/(256*(K:ℝ)*(MK:ℝ))≤(I.card:ℝ):=by
     rw[Nat.card_Ico];have oZ:q≤256*K*MK*(τu-L-L):=by
      calc
       q≤128*K*MK * τu:=hτu_long.le
       _ ≤ 128*K*MK*(2*(τu-L-L)):=Z1 _ (by omega)
       _ = 256*K*MK*(τu-L-L):=by ring
     rw[zF (by positivity)]
     have hr:(q:ℝ)≤256*(K:ℝ)*(MK:ℝ)*((τu-L-L:ℕ):ℝ):=by exact_mod_cast oZ
     linarith
    calc
     η ≤ (1:ℝ)/(16*(K:ℝ)*(MK:ℝ)^2):=by
      have cb:(0:ℝ)<(K:ℝ)*(MK:ℝ)^2:=by positivity
      exact W9 (by positivity) (by linarith)
     _ = ((q:ℝ)/(256*(K:ℝ)*(MK:ℝ)))*((16:ℝ)/((MK:ℝ)*(q:ℝ))):=by
      have :=(Nat.cast_pos (α:=ℝ).mpr eB).ne';have :=(Nat.cast_pos (α:=ℝ).mpr hK).ne'
      have :=(Nat.cast_pos (α:=ℝ).mpr er).ne';field_simp;ring
     _ ≤ (I.card:ℝ) * μ.real D:=mul_le_mul ox oy (by positivity) (by positivity)
   refine⟨t,eT,C,uS,eE,fun v hv y ⟨hyv,hyC⟩=>⟨hyv,?_⟩⟩
   obtain⟨i,hi,uf⟩:=Set.mem_iUnion₂.mp hyC;obtain⟨eY,co⟩:=zw.mp hi;set z:=shiftInt (-(i:ℤ)) y
   have uX:=(hτ_spec (Y eg) (ec eg).1).2.2.2 z uf.1 (shift^[t] z) ⟨qO hX uf.1.1 t,uf.2⟩;intro ⟨k,hk⟩
   have ei:y (-(L:ℤ)+(k:ℤ))=v[k]:=hyv ⟨k,hk⟩;rw[←ei];change (shift^[t] y) (-(L:ℤ)+(k:ℤ))=_;rw[qw]
   set oL:ℕ:=(-(L:ℤ)+(k:ℤ)+(i:ℤ)).toNat;have h1:=uX oL (by omega)
   rw[qw] at h1;dsimp only[z,shiftInt] at h1;have e1:(oL:ℤ) + -(i:ℤ) = -(L:ℤ)+(k:ℤ):=by omega
   have e2:(oL:ℤ)+(t:ℤ) + -(i:ℤ) = -(L:ℤ)+(k:ℤ)+(t:ℤ):=by omega
   rw[e1,e2] at h1;exact h1.symm
end

/-- **Theorem 6 (Universal Superlinear Word-Complexity Lower Bound for Strongly Mixing
Subshifts; Ferenczi 1996, Creutz 2026).**
Every binary subshift `X subset Int -> Bool` supporting a shift-invariant strongly mixing Borel
probability measure `mu` that is not concentrated on a single point (`forall  x, mu {x} < 1`) has
strictly superlinear word complexity: `p_X(q) / q -> +infty` as `q -> infty`. -/
theorem wordComplexity_superlinear_of_stronglyMixing {X : Set (ℤ → Bool)}
    {μ : MeasureTheory.Measure (ℤ → Bool)}
    (hX : IsSubshift X) (hμ : IsShiftInvariantProbOn X μ)
    (hmix : IsStronglyMixingMeasure μ) (hnondirac : ∀ x : ℤ → Bool, μ {x} < 1) :
    Filter.Tendsto (fun q : ℕ => (wordComplexity X q : ℝ) / (q : ℝ))
      Filter.atTop Filter.atTop := by
 classical
 have :=hμ.1;have ey: ∀ x:ℤ → Bool,μ {x}=0:=noAtoms_of_stronglyMixing hμ.2.2 hmix hnondirac
 by_contra eg;rw[Xo] at eg;push Not at eg;obtain⟨ed,ev⟩:=eg;set K:ℕ:=max 1 (Nat.ceil ed+1)
 have hK:1≤K:=ZS _ _;have eB: ∀ N:ℕ,∃ M≥N,Xq X M<K*M:=fun N=>by
  obtain⟨M,ex,eI⟩:=ev (max 1 N);have eH:0<M:=ZQ Nat.zero_lt_one (ZP (ZS _ _) ex)
  have eP:ed<(K:ℝ):=by
   have h1:ed≤(Nat.ceil ed:ℝ):=YD ed;have h2:((Nat.ceil ed+1:ℕ):ℝ)≤(K:ℝ):=Zs.mpr (ZT _ _)
   push_cast at h2;linarith
  exact⟨M,ZP (ZT _ _) ex,by exact_mod_cast (Wo (Nat.cast_pos.mpr eH)).mp (lt_trans eI eP)⟩
 obtain⟨Nch,hNch⟩:∃ Nch:ℕ,(8*K+1)^2=Nch:=⟨_,rfl⟩
 obtain⟨MK,hMK⟩:∃ MK:ℕ,1024*K^2*(8*K)^Nch=MK:=⟨_,rfl⟩;have el:1024≤MK:=by
  rw[←hMK]
  calc
   1024=1024*1*1:=by norm_num
   _ ≤ 1024*K^2*(8*K)^Nch:=zd
    (Z1 1024 (by nlinarith only[hK])) (Yz _ _ (by omega))
 have ew:0<MK:=by omega
 set η : ℝ:=(1:ℝ)/(32*(K:ℝ)*(MK:ℝ)^2);have hη_pos:0 < η:=by positivity
 obtain⟨L,eQ,ef⟩:=qbB ey (YV hη_pos)
 let Y:List Bool → Set (ℤ → Bool):=fun v=>{y | OccursAt v y (-(L:ℤ))}
 let V:Finset (List Bool) :=(Finset.univ:Finset (Fin (2*L+1) → Bool)).image List.ofFn
 have eb: ∀ v:List Bool,v∈V↔v.length=2*L+1:=fun v=>by
  simp only[V,XG,Finset.mem_univ,true_and]
  refine⟨fun ⟨f,hf⟩=>hf▸List.length_ofFn,fun h=>⟨fun i=>v[i.1]'(by omega),
    List.ext_getElem (by simp[h]) (fun _ _ _=>List.getElem_ofFn _)⟩⟩
 have ec: ∀ v:List Bool,zi (Y v):=fun v=>yq v _
 have eh:(V:Set (List Bool)).PairwiseDisjoint Y:=fun u hu v hv er =>X1.mpr (fun y eL eu=>er (by
   have h1:=(qk u y _).mp eL;have h2:=(qk v y _).mp eu
   rw[(eb u).mp hu] at h1;rw[(eb v).mp hv] at h2;exact h1.symm.trans h2))
 have ee:(⋃ v∈V,Y v)=Set.univ:=Set.eq_univ_of_forall (fun y =>
  Set.mem_iUnion₂.mpr ⟨extractWord y (-(L:ℤ)) (2*L+1),(eb _).mpr (qe _ _ _),
   (qk _ y _).mpr (by rw[qe])⟩)
 have ej:∑ v∈V,μ.real (Y v)=1:=by
  rw[←MeasureTheory.measureReal_biUnion_finset eh (fun v _=>ec v),ee,MeasureTheory.probReal_univ]
 have eo:∑ v∈V,(μ.real (Y v))^2 < η:=by
  have eG:∑ v∈V,(μ.real (Y v))^2≤(η / 2) * ∑ v∈V,μ.real (Y v):=by
   rw[Finset.mul_sum];refine Zb (fun v hv=>?_)
   rw[sq,mul_comm];exact Zp (ef v ((eb v).mp hv)).le Zh
  rw[ej,mul_one] at eG;linarith
 have ei:Filter.Tendsto
  (fun t:ℕ=>∑ v∈V,μ.real (Y v∩shift^[t] ⁻¹' Y v))
  Filter.atTop (nhds (∑ v∈V,(μ.real (Y v))^2)):=by
  refine tendsto_finsetSum V (fun v _=>?_)
  have hm:=hmix (Y v) (Y v) (ec v) (ec v);have eA : μ (Y v) * μ (Y v) ≠ ⊤ :=WZ (ZW μ _) (ZW μ _)
  simpa only[Function.comp_def,Zg,WX,sq] using (ENNReal.tendsto_toReal eA).comp hm
 obtain⟨eF,es⟩:=zl.mp (ei.eventually (gt_mem_nhds eo));set eE:=max 1 eF
 obtain⟨q,eK,eC,eD⟩:=qb1 hX hK eB (512*K*MK*(L+eE+1)) (zf (by positivity))
 obtain⟨t,ht,C,eO,eM,en⟩:=qc2 hX hμ ey hK hNch hMK el eQ (ZS _ _) eK eC eD
 have eR:∑ v∈V,μ.real (Y v∩shift^[t] ⁻¹' Y v) < η :=es t (ZP (ZT _ _) ht)
 have ek : μ.real C = ∑ v∈V,μ.real (Y v∩C):=by
  have ez:(V:Set (List Bool)).PairwiseDisjoint (fun v=>Y v∩C) :=
   fun _ hu _ hv er=>(eh hu hv er).mono z5 z5
  rw[←MeasureTheory.measureReal_biUnion_finset ez (fun v _=>(ec v).inter eO)]
  have eJ:(⋃ v∈V,(Y v∩C))=C:=by
   ext y;simp only[ZN,XR];refine⟨fun ⟨_,_,_,et⟩=>et,fun et=>?_⟩
   obtain⟨v,hv,eu⟩:=Set.mem_iUnion₂.mp (ee▸Set.mem_univ y);exact⟨v,hv,eu,et⟩
  rw[eJ]
 have eN : μ.real C ≤ ∑ v∈V,μ.real (Y v∩shift^[t] ⁻¹' Y v):=by
  rw[ek];exact Zb (fun v hv =>Zj (en v ((eb v).mp hv)))
 linarith

/-- **Corollary (Superlinear Word Complexity of Every Nontrivial Minimal Strongly Mixing
Subshift).**
If `X subset Int -> Bool` is a minimal binary subshift with at least two distinct points
(`X.Nontrivial`)
and `mu` is any shift-invariant strongly mixing Borel probability measure concentrated on `X`,
then `p_X(q) / q -> +infty` as `q -> infty`. -/
theorem wordComplexity_superlinear_of_minimal_stronglyMixing {X : Set (ℤ → Bool)}
    {μ : MeasureTheory.Measure (ℤ → Bool)}
    (hmin : IsMinimalSubshift X) (hnt : X.Nontrivial)
    (hμ : IsShiftInvariantProbOn X μ) (hmix : IsStronglyMixingMeasure μ) :
    Filter.Tendsto (fun q : ℕ => (wordComplexity X q : ℝ) / (q : ℝ))
      Filter.atTop Filter.atTop := by
 refine wordComplexity_superlinear_of_stronglyMixing hmin.1 hμ hmix (fun x=>?_)
 have :=hμ.1;obtain⟨y,ee,ec⟩:=hnt.exists_ne x
 have eb:0 < μ ({x}ᶜ) :=
  measure_pos_of_isMinimalSubshift hmin hμ isClosed_singleton.isOpen_compl ⟨y,ee,ec⟩
 have Y : μ {x} + μ ({x}ᶜ)=1:=by
  rw[MeasureTheory.measure_add_measure_compl isClosed_singleton.measurableSet,
   MeasureTheory.measure_univ]
 by_contra ed;have h1 : μ {x}=1:=WB MeasureTheory.prob_le_one (not_lt.mp ed);rw[h1] at Y
 exact eb.ne' ((ENNReal.add_right_inj ENNReal.one_ne_top).mp (Y.trans (add_zero 1).symm))

/-- **Master Resolution of MathOverflow 422596 (Pavlov, 2022).**
Combines all four components of the answer in purely intrinsic subshift terms:
1. *(Explicit computable minimal near-linear example)* There exist an uncountable binary subshift
   `X subset Int -> Bool` (namely `canonicalSubshift`), a Borel probability measure `mu`, a positive
   constant `C`, and a primitive recursive (hence computable) language decision procedure
   `dec : List Bool -> Bool` such that `X` is uniformly recurrent, minimal, topologically strongly
   mixing, and of zero topological entropy; `(X, mu)` is strictly ergodic, measure-theoretically
   strongly mixing, weakly mixing, totally ergodic, non-atomic, and fully supported on `X`;
   `p_X(q) <= C q (log q) (log log log q)^2` for all `q >= 16`; `sum 1 / p_X(q) = +infty`;
   `p_X(q) = o(q (log q) (log log q)^eps)` for every `eps > 0`; and `w in L(X) <-> dec w = true`.
2. *(Full-sequence near-linear realization envelope)* For every `f : Nat -> Real` that is eventually
   positive, has `f(q) / q` eventually nondecreasing, and satisfies `sum n! / f(n!) < infty` (in
   particular whenever `sum 1 / f(q) < infty`), there exist an uncountable minimal topologically
strongly
   mixing zero-entropy binary subshift `X` and a non-atomic strictly ergodic measure-theoretically
   strongly mixing Borel probability measure `mu` on `X` with `p_X(q) = o(f(q))`.
3. *(Arbitrary superlinear subsequence realization)* For every `f : Nat -> Real` with `f(q) / q ->
+infty`
   (without monotonicity or summability), there exist an uncountable minimal topologically strongly
   mixing zero-entropy binary subshift `X`, a non-atomic strictly ergodic measure-theoretically
   strongly mixing Borel probability measure `mu` on `X`, and a strictly increasing sequence
   `qSeq : Nat -> Nat` such that `p_X(qSeq k) = o(f(qSeq k))`.
4. *(Universal superlinear lower bound; Ferenczi 1996, Creutz 2026)* Every binary subshift `X`
   admitting a non-Dirac shift-invariant measure-theoretically strongly mixing Borel probability
   measure `mu` satisfies `p_X(q) / q -> +infty`. -/
theorem mathoverflow_422596 :
    (∃ (X : Set (ℤ → Bool)) (μ : MeasureTheory.Measure (ℤ → Bool))
        (C : ℝ) (dec : List Bool → Bool),
      IsSubshift X ∧ IsUniformlyRecurrentSubshift X ∧ IsMinimalSubshift X ∧
      IsTopologicallyMixing X ∧ IsTopologicallyWeaklyMixing X ∧
      HasZeroTopologicalEntropy X ∧ ¬ X.Countable ∧
      IsStrictlyErgodicSubshift X μ ∧ IsStronglyMixingMeasure μ ∧
      IsWeaklyMixingMeasure μ ∧ IsTotallyErgodicMeasure μ ∧
      (∀ x : ℤ → Bool, μ {x} = 0) ∧
      (∀ U : Set (ℤ → Bool), IsOpen U → (X ∩ U).Nonempty → 0 < μ U) ∧
      0 < C ∧
      (∀ q : ℕ, 16 ≤ q →
        (wordComplexity X q : ℝ) ≤
          C * (q : ℝ) * Real.log (q : ℝ) * (Real.log (Real.log (Real.log (q : ℝ)))) ^ 2) ∧
      (¬ Summable (fun q : ℕ => (1 : ℝ) / (wordComplexity X q : ℝ))) ∧
      (∀ ε : ℝ, 0 < ε →
        Filter.Tendsto
          (fun q : ℕ => (wordComplexity X q : ℝ) /
            ((q : ℝ) * Real.log (q : ℝ) * (Real.log (Real.log (q : ℝ))) ^ ε))
          Filter.atTop (nhds 0)) ∧
      (∀ w : List Bool, w ∈ subshiftLanguage X ↔ dec w = true) ∧
      Primrec dec ∧ Computable dec) ∧
    (∀ f : ℕ → ℝ,
      (∀ᶠ q in Filter.atTop, 0 < f q) →
      (∀ᶠ q in Filter.atTop, f q / (q : ℝ) ≤ f (q + 1) / ((q + 1 : ℕ) : ℝ)) →
      Summable (fun n : ℕ => (Nat.factorial n : ℝ) / f (Nat.factorial n)) →
      ∃ (X : Set (ℤ → Bool)) (μ : MeasureTheory.Measure (ℤ → Bool)),
        IsSubshift X ∧ IsMinimalSubshift X ∧ IsTopologicallyMixing X ∧
        HasZeroTopologicalEntropy X ∧ ¬ X.Countable ∧
        IsStrictlyErgodicSubshift X μ ∧ IsStronglyMixingMeasure μ ∧
        IsTotallyErgodicMeasure μ ∧ (∀ x : ℤ → Bool, μ {x} = 0) ∧
        Filter.Tendsto (fun q : ℕ => (wordComplexity X q : ℝ) / f q)
          Filter.atTop (nhds 0)) ∧
    (∀ f : ℕ → ℝ,
      Filter.Tendsto (fun q : ℕ => f q / (q : ℝ)) Filter.atTop Filter.atTop →
      ∃ (X : Set (ℤ → Bool)) (μ : MeasureTheory.Measure (ℤ → Bool)) (qSeq : ℕ → ℕ),
        IsSubshift X ∧ IsMinimalSubshift X ∧ IsTopologicallyMixing X ∧
        HasZeroTopologicalEntropy X ∧ ¬ X.Countable ∧
        IsStrictlyErgodicSubshift X μ ∧ IsStronglyMixingMeasure μ ∧
        IsTotallyErgodicMeasure μ ∧ (∀ x : ℤ → Bool, μ {x} = 0) ∧
        StrictMono qSeq ∧
        Filter.Tendsto (fun k : ℕ => (wordComplexity X (qSeq k) : ℝ) / f (qSeq k))
          Filter.atTop (nhds 0)) ∧
    (∀ (X : Set (ℤ → Bool)) (μ : MeasureTheory.Measure (ℤ → Bool)),
      IsSubshift X → IsShiftInvariantProbOn X μ → IsStronglyMixingMeasure μ →
      (∀ x : ℤ → Bool, μ {x} < 1) →
      Filter.Tendsto (fun q : ℕ => (wordComplexity X q : ℝ) / (q : ℝ))
        Filter.atTop Filter.atTop) := by
 refine⟨?_,?_,?_,fun _ _ hX hμ hm hd =>wordComplexity_superlinear_of_stronglyMixing hX hμ hm hd⟩
 · obtain⟨Y,hrec,eb,ee,htwm,ec,ed,_,⟨μ,eg,ei,hwm,ef,eh,hsupp⟩,
    ⟨C,hCp,hCbd⟩,hnsum,ho_it,_,_,hiff,hpr,hcomp⟩:=canonicalSubshift_main
   exact⟨canonicalSubshift,μ,C,canonicalDecide,Y,hrec,eb,ee,htwm,ec,ed,
    eg,ei,hwm,ef,eh,hsupp,hCp,hCbd,hnsum,ho_it,hiff,hpr,hcomp⟩
 · intro f el ek en
   obtain⟨P,hP,ec,ho⟩ :=exists_minimal_stronglyMixing_of_factorial_summable f el ek en
   obtain⟨Y,_,eb,ee,_,ed,_,μ,eg,ei,_,ef,eh,_⟩ :=dualBlockSubshift_strictlyErgodic_and_mixing hP
   exact⟨Xp P,μ,Y,eb,ee,ec,ed,eg,ei,ef,eh,ho⟩
 · intro f ej
   obtain⟨P,qSeq,hP,ec,eo,ho⟩ :=
    exists_minimal_stronglyMixing_subsequence_arbitrary_superlinear f ej
   obtain⟨Y,_,eb,ee,_,ed,_,μ,eg,ei,_,ef,eh,_⟩ :=dualBlockSubshift_strictlyErgodic_and_mixing hP
   exact⟨Xp P,μ,qSeq,Y,eb,ee,ec,ed,eg,ei,ef,eh,eo,ho⟩

end Mathoverflow422596

end
