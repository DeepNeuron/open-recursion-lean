# Paper I.1 · Two-site gluing and conditional frustration

[Manuscript](Paper-I.1.tex) · [Main theorem](../../math/OpenRecursionMath/GluePaper.lean) · [Sharp examples](../../math/OpenRecursionMath/GlueSharp.lean)

Two physical signs are common to every page. Each page has up to four
additional signs, disjoint from all other pages, with arbitrary real pair
coefficients and a constant. Repeated copies of the shared edge are summed
before computing influences. The number of pages is arbitrary and finite.
Zero-padding permits smaller pages. No linear terms are allowed.

Let Rᵢ⁺ and Rᵢ⁻ be the two conditional half-ranges of page i once the shared
product is fixed. For pointwise range in [−1,1] put

    E = max(0, Σᵢ max(Rᵢ⁺,Rᵢ⁻) − 1)
    L = Σⱼ √Infⱼ
    κ = 3 − 2√2

Lean proves L + κE ≤ 3. With positive variance the normalized score is at
least 16/(3 − κE)², hence at least 16/9. Positive E makes the inequality
strict. The coefficient κ is best possible. The two complementary pages
(a+b)u/2 and (a−b)v/2 attain E = 1 and L = 2√2. A single Paper I triangle
attains score 16/9. No classification of all multi-page optimizers is claimed.
In particular this does not settle chains with changing shared pairs.

## Verification

Run `bash scripts/check.sh math` on a clean checkout with Lean and
mathlib v4.19.0. The main theorems in namespace OpenRecursion.Math.Glue
have no assumed finite coverage, moment, or numerical data hypotheses.
The finite reductions rely on `native_decide`. The printed axiom lists
include Lean.ofReduceBool, propext, Classical.choice and Quot.sound.
The algebraic escape_cost lemma avoids native evaluation.

- GlueModel, GlueOrbit and GlueSupport encode the sector box and prove the
  linear support principle. The tilt argument handles the two most degenerate
  orbits without trusting their neighbor lists.
- GlueCone, GlueMasks and GlueVerify are mechanical 17-coordinate
  specializations of Paper I's checker. GlueCheck0 through GlueCheck8 check
  local improvement on 232 representatives. GlueBalance assembles them.
- GlueProfiles and GluePair bound the contribution of two distinct pages
  using integer upper bounds on four square roots per representative.
- GlueDual, GlueLocal and GlueSparse give a supporting functional for L,
  invoke Paper I for one balanced page and bound the common-site loads.
  GluePrice finds a single multiplier compatible with all pages.
- GlueSectors allocates the observed endpoint slack. GlueDeficit proves
  the penalty after recentering. GlueCube and GluePaper identify the
  physical Walsh polynomial, its variance and individual flip influences.
- GlueSharp proves the exact penalty example, quantitative score bound,
  single-page equality and a separate necessary cost for escape. Examples.lean
  checks three broken local certificates and their positive control.

## Replay and provenance

The Python programs are optional. Tested with Python 3.12, NumPy 2.3.5,
SymPy 1.14 and SciPy 1.17. From this directory run

```sh
python discover.py
python attack.py
python specialize.py
python model.py
git diff --exit-code -- ../../math/OpenRecursionMath
```

The last two Python commands regenerate tracked files. Use a fresh checkout
and rebuild after changes to included text. The independent attack has its
own pointwise LP and exact coefficient sweep and reads no seed or hint files.
See [attack.log](attack.log). Its 539,399 tests count distinct combinations
of conditional extrema, terminal loads, sorted private loads and terminal
edge choices after symmetry reduction. The score comparison uses integers.
The root test detects violations above rounding precision and is one-sided.
LP solutions depend on solver and tie-breaking.

The untrusted discovery script adapts recurrent-rings/six.py. It regenerates
the 234 rows of seeds.txt from a single complementary gate by walking the
17-dimensional polytope. Each row gives 15 lexicographic edges, a constant,
a tilt and a positive denominator. The direct edge is first. GlueData/points.txt
rescales these to denominator 232792560 and shifts integers by this amount
for parsing. Every entry of GlueData/batch*.txt is a Paper I style cone
certificate separated by a vertical bar. The 17 signed bytes per normal
or direction are offset by 128. Destination tags encode the seed modulo
234 and a generator word in base 12 with digits 1 through 11. The decoder
reads at most 24 digits. The seven sign actions include output negation.
The other four generators are adjacent swaps within the terminal and
private sets. The generator reports 483,832 images. This census is not a
premise or a conclusion of the Lean bound.

OpenAI Codex assisted with mathematics, code, computational checks and
writing. The algorithmic cross-check does not constitute independent
human peer review.
