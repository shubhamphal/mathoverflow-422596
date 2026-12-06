module

public import Mathlib.Computability.Partrec
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
set_option maxSynthPendingDepth 3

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

/-- Measure-theoretic strong mixing implies measure-theoretic weak mixing (Cesaro correlation
decay) for every Borel probability measure on `Int -> Bool`. -/
theorem isWeaklyMixing_of_isStronglyMixing {μ : MeasureTheory.Measure (ℤ → Bool)}
    [MeasureTheory.IsProbabilityMeasure μ] (hmix : IsStronglyMixingMeasure μ) :
    IsWeaklyMixingMeasure μ := by
  sorry

/-- Measure-theoretic strong mixing implies total ergodicity (ergodicity of `shift^[k]` for all
`k >= 1`) for every shift-invariant Borel probability measure on `Int -> Bool`. -/
theorem isTotallyErgodic_of_isStronglyMixing {μ : MeasureTheory.Measure (ℤ → Bool)}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hmp : MeasureTheory.MeasurePreserving shift μ μ) (hmix : IsStronglyMixingMeasure μ) :
    IsTotallyErgodicMeasure μ := by
  sorry

/-- Every shift-invariant Borel probability measure supported on a minimal subshift has full
topological support: every open set meeting `X` has strictly positive measure. -/
theorem measure_pos_of_isMinimalSubshift {X : Set (ℤ → Bool)}
    {μ : MeasureTheory.Measure (ℤ → Bool)}
    (hmin : IsMinimalSubshift X) (hμ : IsShiftInvariantProbOn X μ)
    {U : Set (ℤ → Bool)} (hU : IsOpen U) (hne : (X ∩ U).Nonempty) :
    0 < μ U := by
  sorry

/-- Every minimal subshift admitting a shift-invariant measure-theoretically strongly mixing Borel
probability measure is topologically strongly mixing and topologically weakly mixing. -/
theorem isTopologicallyMixing_of_minimal_stronglyMixing {X : Set (ℤ → Bool)}
    {μ : MeasureTheory.Measure (ℤ → Bool)}
    (hmin : IsMinimalSubshift X) (hμ : IsShiftInvariantProbOn X μ)
    (hmix : IsStronglyMixingMeasure μ) :
    IsTopologicallyMixing X ∧ IsTopologicallyWeaklyMixing X := by
  sorry

/-- Every non-Dirac shift-invariant strongly mixing Borel probability measure on `Int -> Bool` is
non-atomic (`mu {x} = 0` for all `x`), and every support set `X` with `mu X = 1` is uncountable. -/
theorem noAtoms_of_stronglyMixing {μ : MeasureTheory.Measure (ℤ → Bool)}
    [MeasureTheory.IsProbabilityMeasure μ]
    (hmp : MeasureTheory.MeasurePreserving shift μ μ) (hmix : IsStronglyMixingMeasure μ)
    (hnondirac : ∀ x : ℤ → Bool, μ {x} < 1) :
    ∀ x : ℤ → Bool, μ {x} = 0 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- Exact language membership characterization for `canonicalSubshift` via `canonicalDecide`. -/
theorem canonicalDecide_iff (w : List Bool) :
    w ∈ subshiftLanguage canonicalSubshift ↔ canonicalDecide w = true := by
  sorry

/-- The decision procedure `canonicalDecide` for `subshiftLanguage canonicalSubshift` is primitive
recursive, and hence Turing computable. -/
theorem canonicalDecide_primrec_and_computable :
    Primrec canonicalDecide ∧ Computable canonicalDecide := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end Mathoverflow422596

end
