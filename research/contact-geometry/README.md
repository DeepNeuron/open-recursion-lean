# Contact sets and local minima of maximum influence on the Boolean cube

Public research draft for author review. This branch is separate from the package build.

* [main.tex](main.tex) is self-contained. Run pdfLaTeX twice. The paper workflow includes the PDF, source and log as a review artifact.
* [FourthOrder.lean](FourthOrder.lean) concerns the eight-bit example only. It uses real parameters, integer vertex sums and all eight directions. The rank and contact theorems and the four-variable classification are proved on paper.
* [audit.js](audit.js) searches for feasible descent using centered matrices and checks steps using vertex and edge sums. [orbits.js](orbits.js) uses signed graphs and direct witness tests. Both run with Node.js without dependencies.

## Reproduction

From the repository root with the pinned Lean toolchain and Bash available, run

```bash
cd math
file=../research/contact-geometry/FourthOrder.lean
mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' "$file")
lake exe cache get "${modules[@]}"
lake env lean -DwarningAsError=true -j1 -s 131072 "$file"
cd ../research/contact-geometry
node audit.js
node orbits.js
for i in 1 2; do pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex || exit 1; done
```

The quadratic audit checks 23,660 candidate and family pairs. It finds and verifies 13,098 improving steps, excluding 346 of 364 candidates up to output sign. The cubic test uses the 40 nonzero sign representatives on four bits and 304 five-bit representatives. For the latter, order the degree-three masks by increasing integer, with the first variable in the low bit. Give coefficient −1, 0 or +1 the ternary digit 0, 1 or 2. The first mask gives the least significant digit. Retain codes divisible by 97 with first nonzero coefficient positive. Across four level choices all 1,289 rank violations produced direct improvements.

The signed graph check covers 728 nonzero sign patterns in 13 orbits. Neither computation makes a claim about all real coefficients or proves a dimension-independent influence bound.
