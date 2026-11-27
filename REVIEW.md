# Verification and literature notes

Date: 2026-11-27

## Source and theorem audit

The six files in `lean/` are exactly those supplied in `Mizzi_verified_sources.zip`. The `SHA256SUMS` manifest was calculated from those bytes, and agrees with the earlier hash record. Static inspection confirms 82 `#print axioms` commands. The user's successful compilation logs give standard-axiom-only output for those designated declarations. The archived audit-output excerpts now cover all 82 declarations (51 retained from v0.4 and 31 recovered verbatim from the successful local-run messages). They are excerpts, not full raw logs or a new independent run. The source comments retain their historical development context; no source bytes or hashes were changed.

- `Original1`: finite common vertex type `Fin n`, simple symmetric irreflexive adjacency, connectedness of both base graphs, non-isomorphism, isomorphic canonical double covers; existential odd `k >= 3`, disjunctive placement of two separate `k`-cycles versus a `2*k` cycle. Equal base order follows from equal cover order.
- `Original2`: finite connected simple graph, ordinary asymmetry, unexpected double-cover automorphism distinct from identity and layer swap; odd `k >= 3` and both cycles.
- `Strengthened2`: same hypotheses, cycles vertex-disjoint.
- `full_packing_final`: general finite enumerated vertex type, prime odd `p`, odd `k >= 3`, one `k`-cycle and an indexed family of `p/2` cycles of length `2*k`, with separation between all distinct members and the short cycle.
- `Cycle` requires injectivity within the specified length, all consecutive edges and the closing edge; `Separate` requires disjoint vertices. No induced-cycle requirement.

The paper uses the common-modulus reflection lemma as a unified mathematical presentation. The formal code proves the required even/odd cases and endpoint results, not necessarily that exact generalized lemma statement. The manuscript does not treat every intermediate mathematical observation in the text as individually formally checked.

## Prior work and scope

Sources checked on 2026-11-27:

- Mizzi, [arXiv:2603.27559v4](https://arxiv.org/html/2603.27559v4), §§1, 7. The paper assumes connected graphs unless stated otherwise and normally excludes bipartite and non-vertex-determining graphs. Our finite connected statements do not require vertex determination or non-bipartiteness as separate hypotheses.
- Srivastava, [arXiv:2608.15281v1](https://arxiv.org/abs/2608.15281v1). Counterexample to the earlier unrestricted unstable-graph formulation, not the asymmetric revised hypothesis. Mizzi v4 §7 explicitly explains that the counterexample has a nontrivial ordinary automorphism.
- Bychawski, [arXiv:2406.06267v1](https://arxiv.org/html/2406.06267), §6 Theorem 6.2 and §7: earlier inverse-pair/group structure and independent orbits in asymmetric graphs; adjacency matrix descriptions of TF-isomorphisms. These are not claimed as new contributions.
- Lauri, Mizzi and Scapellato, [Discrete Applied Mathematics 266 (2019), 85–91](https://www.um.edu.mt/library/oar/handle/123456789/111414). Bibliographic record and abstract verified; full text is restricted at that repository. Do not assert a specific theorem from this source solely on that basis.

- Gross, J. L. and Tucker, T. W., *Generating all graph coverings by permutation voltage assignments*, Discrete Mathematics 18 (1977), 273–283; *Topological Graph Theory*, Wiley, 1987, Theorem 2.4.3 (pp. 83–84). The equal-fiber cycle decomposition is classical. The common-modulus argument selects a covering subgraph inside unequal blocks and uses this decomposition; the application to the forced odd quotient cycles is the focus, not a claim of novelty for the general lift principle.

Targeted public searches for Mizzi + cycle + TF-cousins + proof and the arXiv identifier did not surface a separate full proof of the two revised conjectures. This is a limited negative search result, not a proof of novelty.

The manuscript is not a peer-reviewed publication.
