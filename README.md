# Combinatorial Rigidity of Forgetful-Map Graphs on $M_{0,n}(F)$

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.24607948-blue.svg)](https://doi.org/10.5281/zenodo.24607948) · Originally published 2026-11-27 ([10.5281/zenodo.24607949](https://doi.org/10.5281/zenodo.24607949))

[**Open the manuscript (PDF) →**](https://tavisrudd.github.io/m0n-forgetful-rigidity/m0n_forgetful_rigidity.pdf)

For $n \ge 5$ and a field $F$, let $M_{0,n}(F)$ be the moduli space of $n$
ordered distinct points on $\mathbb{P}^1(F)$ modulo $\mathrm{PGL}(2,F)$, and
let $G_n(F)$ be the undirected graph on $M_{0,n}(F)$ joining two configurations
when they agree under at least one of the $n$ forgetful maps
$M_{0,n}(F) \to M_{0,n-1}(F)$.

## Mathematical scope

This manuscript proves a point-set combinatorial counterpart to the
Bruno–Mella and Fantechi–Massarenti automorphism theorems:

1. **Full rigidity and field recovery.** For every $n \ge 7$ with
   $|F| \ge n$, for $n = 6$ with $|F| \ge 10$, and for $n = 5$ with
   $|F| \ge 14$ (computation certifies the cases $|F| = n \in \{7,8\}$ and
   adds $\mathbb{F}_7, \mathbb{F}_9$ at $n = 6$ and
   $\mathbb{F}_{11}, \mathbb{F}_{13}$ at $n = 5$), every graph
   isomorphism $G_n(F) \to G_n(F')$ to a graph over an arbitrary field $F'$
   forces $F \cong F'$ and is uniquely induced by
   $S_n \times \mathrm{Iso}(F, F')$. In particular,
   $\mathrm{Aut}(G_n(F)) \cong S_n \times \mathrm{Aut}(F)$ and
   $\mathrm{Aut}(G_n(\mathbb{R})) = S_n$.
2. **Sharp $n = 5$ vs. $n \ge 6$ phase transition.** For the Bol $5$-web graph
   $G_5(F)$, non-fibre cliques reach size $10$; we prove the sharp universal
   bound $|C| \le 10$ via Chasles's theorem and a Klein-four coset lemma, with
   characteristic-dependent refinements for cliques meeting a fibre in four
   points. For $n \ge 6$, non-fibre cliques vanish over every field, so fibres
   form a partial linear space recovered from edge neighbourhoods and grouped
   into $n$ fibration classes by a common-transversal relation. For
   $|F| = n \ge 9$ the fibres have two points, and the classes come from the
   $6$-cycles instead.
3. **Partial forgetful maps and small-order boundary.** We establish the
   $k$-of-$n$ forgetful-map rigidity threshold at $k = n - 1$, classify the
   small-order exceptions at $n = 5, 6$ (explaining the transitive exceptions
   via normalizer quotients $N_{S_n}(H)/H$ and $G_5(\mathbb{F}_9)$ via
   piecewise Frobenius), and give a deterministic $O(|V| + |E|\,n^2)$
   adjacency-list recognizer for $G_n(\mathbb{F}_q)$ ($n \ge 7$ with
   $q \ge n + 1$, or $n = 6$ with $q \ge 10$).

## Trust boundary

- **Written proofs.** The stable-range rigidity theorem ($|F| \ge 14$ for
  $n = 5$, $|F| \ge 10$ for $n = 6$, $|F| \ge n + 1$ for $n \ge 7$, and all
  prime powers $q = n \ge 9$), the $k$-of-$n$ hierarchy theorem (except at
  $k = n - 1$ for $G_{6,5}(\mathbb{F}_7)$, $G_{6,5}(\mathbb{F}_8)$, and
  $G_{5,4}(\mathbb{F}_7)$, the last from the census in the cited continuation
  paper), the $O(|V| + |E|\,n^2)$ recognizer correctness,
  and the universal upper bounds plus $\mathbb{Q}(\omega)$ sharpness of the
  $10$-clique theorem are conventional written mathematics independent of
  computation.
- **Computational certificates.** Finite extensions
  ($G_5(\mathbb{F}_{11}), G_5(\mathbb{F}_{13}), G_6(\mathbb{F}_7),
  G_6(\mathbb{F}_9), G_{6,5}(\mathbb{F}_7), G_{6,5}(\mathbb{F}_8),
  G_7(\mathbb{F}_7), G_8(\mathbb{F}_8)$), finite attainment clauses, symbolic cross-checks, the
  $G_5(\mathbb{F}_9)$ piecewise-Frobenius check, the $\mathbb{F}_8$ normalizer
  quotients, and recognizer benchmarks are backed by four deterministic
  Python/SymPy/`nauty` scripts and JSON certificates in `verification/`.
- **External tools.** Upper bounds on finite automorphism groups rely on
  `nauty` (`dreadnaut`); lower bounds and generator closures are verified
  edge-by-edge in Python. No Lean formalization is claimed.

## Verification

From this directory, run the verification suite and manuscript build inside the
Nix environment (or with Python 3, SymPy, `nauty`, and `pdflatex` on `PATH`):

```sh
nix develop --command make check
```

To replay only the four computational certificates and their SHA-256 checksums:

```sh
nix-shell -p nauty 'python3.withPackages (p: [p.sympy])' --run 'make verify'
```

## Files

- `m0n_forgetful_rigidity.tex` — manuscript source;
- `m0n_forgetful_rigidity.pdf` — compiled manuscript;
- `verification/bol_web_census.py`, `verification/bol_web_census.json` —
  $G_4$ and $G_5$ automorphism orders and exact max non-fibre cliques for
  $q \in \{5,7,8,9,11,13,16,17,19,25\}$;
- `verification/g5_ten_clique_and_boundary.py`,
  `verification/g5_ten_clique_and_boundary.json` — symbolic Chasles/$V_4$/char-$3$
  identities, $G_5$ boundary resolutions ($q \in \{5,7,8,9\}$), and exact
  maxima of non-fibre cliques with four points on a fibre
  ($q \in \{8,9,11,16,17,27\}$);
- `verification/m0n_boundary_and_hierarchy.py`,
  `verification/m0n_boundary_and_hierarchy.json` — harmonic $4$-cycle identities,
  $G_5(\mathbb{F}_9)$ piecewise Frobenius, $n = 6$ boundary, $G_7(\mathbb{F}_7)$,
  $G_8(\mathbb{F}_8)$, $G_7(\mathbb{F}_8)$ common transversals, and $G_{6,5}, G_{6,4}$ hierarchy;
- `verification/m0n_recognizer_and_f8.py`,
  `verification/m0n_recognizer_and_f8.json` — $n \ge 6$ adjacency-list
  recognizer tests, negative controls, and $\mathbb{F}_8$ normalizer quotients;
- `verification/SHA256SUMS` — SHA-256 checksums for all verification scripts
  and JSON certificates;
- `Makefile` — reproducible manuscript build and verification targets;
- `flake.nix` — standalone Nix development shell;
- `.zenodo.json` — Zenodo deposition metadata;
- `LICENSE` — CC BY 4.0 license.

## AI assistance

This project was developed with extensive assistance from OpenAI Codex and
Anthropic Claude. Under the author's direction, the systems assisted with
proof exploration, literature research, exact computation, verification,
and manuscript drafting and revision. The author checked the resulting
arguments, computations, code, and cited sources, reviewed and edited all
AI-assisted material, and assumes responsibility for all content.

## Citation

Archival Zenodo DOI: [`10.5281/zenodo.24607948`](https://doi.org/10.5281/zenodo.24607948).
The `.zenodo.json` file records deposition metadata for Zenodo.

## License

The manuscript and repository contents are licensed under CC BY 4.0; see
[`LICENSE`](LICENSE).
