The finite compiler translates primitive computations and composes their
semantic proofs. Adding a puzzle, renaming a helper, or combining supported
primitives must not require a family recognizer. Consumers use ordinary
`import Lynth` and `by lynth`.

The current implementation has two frontends and one verified SAT contract:

- `Codec` composes bit layouts with a decoding roundtrip. Its representation
  algebra supports Boolean values, finite scalars, products, sums, refinements,
  dependent tuples, dependent pairs, computable equivalences, and empty types.
  The automatic word frontend currently derives layouts for Bool, Unit, Fin,
  BitVec, products, sums, options, finite enums, finite functions, and suitable
  structures. It recovers bounds on Nat fields from their proof fields and
  reconstructs proof fields from the field representations. Unsupported
  constraints are rejected, rather than erased.
- `Index` supplies a finite enumeration with a right inverse. Lists may have
  duplicates. Function layouts allocate a slice per index and consistently
  select the index given by that inverse. They do not enumerate complete
  functions. `IndexMeta` derives indices from type and constructor metadata.
  `StructureMeta` derives structure equivalences; `DatatypeMeta` decomposes
  admissible constructors into sums of products. Kernel-checked case analysis
  removes impossible indexed constructors. Fixed indexed recursive types,
  such as a two-element bit list, reuse the same derivation recursively.
  Unbounded recursion and unsupported dependent payloads are rejected.
  Compiler implementation declarations remain private.
- `Circuit` and `Stage` provide a typed shared Boolean DAG and compositional
  soundness and completeness proofs, including partial SAT models. `Procedure`
  reflects logical connectives and finite quantifiers, then compiles Boolean
  applications by their types and truth tables. A worklist and cached prefix
  proofs preserve source sharing.
- `WordProcedure` reflects bounded data and arithmetic into Std's verified
  `BVExpr` bitblaster. Boolean results are one-bit words, so conditions and
  comparisons can feed arbitrary supported arithmetic compositions without
  expanding a decision tree over combinations of conditions. Definitions,
  projections, matches on decoded data, and applications through conditionals
  are reduced generically. Primitive arithmetic is preserved at unfolding
  boundaries. Named syntax definitions and proof theorems share repeated work.
  Widths come from the typed expressions and codecs, including widths computed
  from runtime metadata. Finite quantifiers in this frontend build circuit
  folds at runtime; the older Boolean frontend retains its original policy.
  Beta reduction precedes primitive classification. Closed metadata objects
  can be compiled through a typed parameter and applied afterward, so type
  checking does not need to evaluate large metadata containers. Computable
  metadata propositions remain host computations; input-dependent propositions
  continue through logical reflection.
  Runtime layouts cover variable-width bitvectors, nonempty finite scalars,
  finite function tables, and finite membership lists with duplicate entries.
  Natural-number indices bounded by `<` or `≤` also accept runtime metadata
  bounds, including empty strict bounds.
- `CaseMeta` translates metadata constructor branches into separate data and
  proof case trees. This handles proposition-valued matches and optional
  constraints with unbounded metadata fields. It also stages Nat/Int circuit
  branches with different widths, without enumerating the fields' values.
  Constructor reduction works inside enclosing matches. Empty finite values
  eliminate unreachable branches. Projection parameters are inferred from
  their actual argument types, and proof irrelevance removes input occurrences
  in proof arguments only after checking the proposition and replacement proof.
  Projection reduction exposes known constructors and leaves unresolved
  dependent eliminators to staging. This avoids the earlier loose-variable
  panic in dependent tuple compilation.
  Nested compiled matchers reduce their known constructor discriminants before
  looking for the next metadata case, including shared pattern alternatives.
  Helper unfolding at a finite projection can expose a controlling metadata
  decision without enumerating the values of its constructor payloads.
- `Slots` represents a finite list allocation using optional payload rows.
  Its map, filter, filterMap, takeWhile, cons, append, and scalar-consumer bridges
  are kernel-proved. `SlotsMeta` composes these layouts; `BVNatFold` sums
  heterogeneous words in a shared width derived from their representable
  upper bounds. That width is computed once per sum. Boolean folds compile
  arbitrary steps from the two accumulator
  rows, including folds over synthesized filtered lists. Runtime metadata
  controls the allocation; source elaboration does not enumerate the rows.
  Pure metadata collection arguments can be staged separately so row callbacks
  share their materialized values.
- `SlotsFlatMap` composes outer and inner allocations for `List.flatMap`.
  Its reusable theorem preserves list order and omits absent rows without
  requiring a default payload. The frontend reifies each callback against
  both the synthesized input and its row payload. Captured synthesized state
  therefore remains symbolic. Nested flattening, filters, conditional lists,
  reversal, and scalar consumers reuse the existing primitives. Inner
  allocations currently require a common width independent of the callback
  payload and synthesized input; filters and conditional allocations retain
  their proved bounds.
- `SlotsEqual` proves sequence equality from length and the values at equal
  prefix ranks. It handles filtered lists, repeated values, different allocations,
  and nested lists, with reusable correctness theorems. The frontend composes
  these constraints with its existing scalar and Boolean interpreters.
- Conditional lists allocate both branches and guard their rows. Reversal
  reverses the allocation indices. `SlotsRead` proves indexed access using
  prefix ranks, and `BVSelection`/`BVIntSelection` lower those reads into
  selection folds. Nat and Int rows may have different widths; widening and
  sign extension preserve their exact values. Bool and BitVec reads retain
  their fixed widths. Defaults, empty lists, and synthesized indices use the
  same rules. Vector conditionals also compose directly in the word language.
- `ReifiedFold` proves a general fold homomorphism. Scalar Nat/Int steps compile
  once against a symbolic syntax accumulator and carry their exact widths between
  iterations. Finite accumulator states reuse their compositional codecs and
  carry a packed state circuit. Functions, records, and words compose through
  this interface without enumerating the state space. Explicit represented
  leaves use type-aware equality for metadata widths; ordinary DAG memoization
  retains hashed lookups.
- Primitive `Nat.rec` with a definitionally constant motive and a metadata
  iteration count lowers to a proved fold over `List.range`. Its step can
  compose the existing scalar, Boolean, word, record, and function operations.
  Proof-producing context rewriting also handles recursors under applications
  and projections. Dependent motives and assignment-dependent iteration counts
  still need additional certified representations and allocation bounds.
- `Reachability` computes positive and reflexive transitive closure over a
  certified finite index. Vertex elimination handles cycles, duplicate index
  entries, and empty carriers without choosing a default vertex. Its generic
  proofs connect the Boolean computation to `Relation.TransGen` and
  `Relation.ReflTransGen`. Native metadata evaluation materializes intermediate
  matrices; symbolic compilation reuses represented finite function states.
  `BVReachability` additionally updates whole bitvector rows for metadata
  endpoints. Its observation theorem proves equality to the same closure
  computation. Circuit construction uses quadratic many row updates instead
  of cubic many scalar updates; the resulting bit-level relation still has
  the expected closure cost. Synthesized endpoints retain the general path.
- `Guarded` separates finite raw data from the proof fields needed to construct
  a source value. Its compiled reduction requires validity for SAT decoding and
  a roundtrip for completeness. Runtime-empty finite scalars, bounded Nat
  subtypes, their products, and finite functions use this path without a default
  source inhabitant. Proof-valued quantifiers compile as guards; branch circuits
  must be independent of their local proof arguments. Ordinary witnesses and
  Meta Option specifications reuse the same guarded relation.
  Certified Option results also work without function arguments: a single
  `Option` witness uses the same SAT/UNSAT contract as a solver family.
  `GuardedIndex` derives a guarded ordinal layout from any certified complete
  finite index, including empty and duplicate metadata supports. Observations
  of decoded indexed values consume that ordinal directly; projections and
  nested applications do not have to encode the decoded payload again.
  Logical reflection accepts the caller's certified finite-support resolver.
  Universal and existential quantifiers can therefore enumerate valid rows of
  refined source types, rather than requiring a separate total codec.
  This composes with products, empty domains, extra metadata predicates,
  nested quantifiers, and bounds depending on an outer quantified value.
  The same right-inverse theorems preserve universal and existential meaning;
  no default value of an empty source type is introduced. The older Boolean
  frontend keeps its existing resolver and policy.
- Runtime-size vectors use finite function tables. Fixed-length lists use a
  proved equivalence with such a table; additional list constraints remain
  validity guards. Empty element types and zero lengths compose through the
  guarded decoder. Solver specifications inside certified answer sums use the
  same relation compiler instead of allocating an entire solver table.
- Variable-length lists use a fixed allocation of optional rows and a proved
  padding/compaction retraction. The compiler accepts explicit length upper
  bounds and bounds proved from `Nodup` over a complete finite index. Uniform
  pointwise bounds compose with finite function tables, including lists and
  bounded naturals. Bounded lists of naturals also retain member bounds.
  Product refinement projects the complete relation onto each field, proves
  its restrictions, and distributes independent restrictions through a shared
  product equivalence; the complete original relation remains the SAT guard.
- Sequence slicing and zipping preserve metadata allocations. Prefix ranks
  account for filtered or absent rows. Optional indexing lowers through a
  reusable naturality theorem to mapped `getD` reads; endpoint observations
  use direct selection folds. Mapped payload types need not have a finite
  enumeration, and optional reads require no default payload.
  Universal predicates over a zip compare present rows at equal sequence
  ranks, avoiding intermediate indexed reads. Proved rank equations for
  dropping and mapping simplify these compositions before circuit generation.
  Compiler row projections reduce before finite application selection, and
  primitive Boolean/arithmetic composition is translated before searching its
  individual conditions for optional reads.
- Reification can reuse a parameterized result at fresh metadata loop indices.
  The cache key includes the parameter types and source expression; rebasing
  rejects references to locals outside the current scope. Layout dependencies
  stay fixed, and every reused result passes the ordinary word proof check.
  Computable metadata-dependent conditionals retain their local proofs in
  scoped native branches. Known decisions select their branch before
  reification; genuinely assignment-dependent conditions use SAT circuits.
  Metadata abstraction avoids discriminants occurring in captured local types.
- Bounds inferred from a relation carry a proof that every source solution
  satisfies the proposed restriction. `Compiled.ofRefinement` transports both
  decoding and completeness through that proof. The frontend applies it to
  bounded Nat goals and fixed-length list goals, including runtime metadata
  bounds. Disjunctions can combine natural bounds using a maximum; the whole
  implication is still checked by the kernel before a bound is accepted.
  Candidate collection also follows quantified predicates while keeping
  binder-local values out of metadata bounds. Fixed-length Nat lists can use
  bounds proved for every member, including bounds implied by composed
  arithmetic. Refinement retains source constraints when a field needs such
  a bound to obtain a finite representation.
- Proof-constrained structures with independent finite data fields use a
  constructor-derived equivalence with a refined data product. Their proof
  fields become logical guards, including dependencies on earlier proofs.
  Structure, product, subtype, and function equality compose through proved
  injectivity and extensionality rules. Equality between proofs uses kernel
  proof irrelevance. Tests cover involutive transition functions, permutations,
  dependent proof fields, and an empty structure declared in `Type`.
- Opaque metadata functions accept guarded finite arguments through a partial
  table index. Valid decoder rows are filtered from a complete raw support;
  a proved right inverse finds an encoded row for every source value. No
  default source inhabitant is required. Function-valued arguments have a
  finite support whose ordinal is expressed as a list sum. Synthesized
  functions retain their field codecs. Runtime validity decisions use logical
  reflection and the compiler's existing proved rewrites. Argument abstraction
  is kernel-checked, and table lowering precedes distribution of unrelated
  metadata conditionals.
- `BVTable` extends finite application from Boolean results to natural,
  signed integer, and bitvector results. Row widths are computed from the
  represented rows; natural widening and signed extension preserve their
  exact values. A proved ordinal equality connects the selected row to the
  original source application. Nested and curried applications, scalar
  projections from metadata records, and runtime-empty argument types use
  the same rule. Scalar lowering selects opaque function applications inside
  a context; primitive projections stay with their own interpreters, and
  nonrecursive sum elimination can reuse finite application. A lookup uses a
  linear selection circuit in its row count and result width, rather than
  enumerating complete assignments.
- `BVEncodedTable` can select semantic support rows by equality of their
  certified encodings. Encoder injectivity follows from the codec roundtrip;
  partial decoders and duplicate support rows are allowed. All four scalar
  result types reuse the same selection laws. A value supplied by a guarded
  decoder uses that actual presentation and validity proof, including
  pointwise application of represented functions. This avoids reconstructing
  an ordinal through the same dependent eliminator. Other applications retain
  ordinal lowering with the encoding method available as a generic alternative.
  Active application arguments are tracked while lowering a lookup. Revisited
  arguments are decomposed further instead of recursively requesting their
  own ordinal, including through metadata functions and dependent conditionals.
- `List.findIdx` and `List.idxOf` lower to the length of a proved prefix.
  Existing allocation, filtering, and prefix rules then compose search with
  symbolic predicates. This covers first matches, absent matches, empty
  inputs, and searches after filtering, as well as partial table row lookup.
- List permutation compares multiplicities over the combined finite supports,
  using the same reflected equality callback as other constraints. Filtering,
  duplicate values, metadata targets, and nested list equality compose through
  the existing list operators.
- Canonical guarded presentations have an optional, proved encoder inverse.
  A private simplifier cancels encoding of an already decoded valid value.
  This avoids reconstructing list encodings during opaque table lookup while
  leaving noncanonical guarded presentations available. Each simplification
  carries an equality checked by the kernel.
  Cancellation also runs after finite projections expose nested encoders,
  and accepts supplied validity proofs as expressions, including function
  applications, rather than requiring a named proof in the local context.
- Guarded sums retain a validity condition for the selected branch. Empty
  source types use an invalid unit representation without a default source
  value. Constructor equivalences compose these primitives into nonrecursive
  data with constrained payload types. `GuardedPredicate` pushes predicates
  through sums, products, equivalences, total and empty presentations before
  branch proof arguments are introduced. This keeps dependent proofs in
  their proper branch, including inside generated Meta solvers.
- Pairwise list relations compare present allocation rows in their original
  order. This preserves filtering and duplicate payload semantics. Proof-free
  record fold states can carry separate Nat/Int syntax words with changing
  widths alongside fields with finite codecs.
- Semantic decoders remain shared source definitions. A kernel-checked equality
  gives each one an executable presentation with the same closed telescope.
  A local compiler simplification theorem selects that presentation for native
  code. Source reflection retains its original primitive interfaces, including
  conditionals, and native normalization preserves existing case interfaces.
  An exported generated solver is checked from a separate ordinary consumer
  module.
  Nonrecursive kernel recursors, including partial applications, receive
  definitionally equal native case interfaces. The same normalization applies
  at the final program boundary so metadata widths bundled with a codec do
  not retain an unsupported kernel recursor.
- `TransportMeta` erases equality transports whose endpoint types are
  definitionally equal. A reusable heterogeneous equality theorem and
  congruence proofs justify this for arbitrary proof-dependent motives and
  enclosing expressions. Transports between different types remain explicit.
- `FiniteSet` allocates membership bits over a finite index. Its support
  removes duplicate index entries, so cardinality counts each value once.
  `FiniteSetMeta` lowers union, intersection, difference, insertion, filtering,
  image, equality, and conditionals through membership theorems. Cardinality
  reuses the list compiler. The automatic representation currently requires a
  finite index for the element type.
  `Set.ncard` uses a proved characteristic predicate over the deduplicated
  index. A computable equality derived from the index also covers finite
  function types. Cardinalities nested in metadata computations are lowered
  with equality proofs before native evaluation. `Finset.sum` preserves the
  caller's additive instance and lowers to a proved list sum or fold; the
  existing scalar and represented-state compilers handle the accumulator.
  Membership rewriting dispatches on the exposed primitive head. Unknown
  producers continue to ordinary reflection and finite application, avoiding
  speculative unification against unrelated collection implementations.
  Set and finite-set disjointness lower through extensional membership
  theorems before lattice unfolding can introduce quantifiers over sets.
  Equality of sets similarly compares membership in an indexed carrier.
  Ordinary list membership lowers to an element-wise Boolean fold with a
  shared correctness theorem, including membership inside set predicates.
  Scalar observations distribute through conditionals before finite opaque
  application tables are attempted, while decoded inputs retain their
  representation boundaries.
- `SetSupport` derives completeness certificates for finite set-producing
  expressions instead of requiring the entire element type to be enumerated.
  Metadata images and ranges, unions, intersections, differences, insertions,
  singletons, and conditionals compose supports. Cardinality deduplicates the
  support and reflects membership. Guarded universal and existential quantifiers
  reuse these certificates, including nested images with unbounded intermediate
  types. Source examples include large integers and Unicode labels. Supports
  whose values depend on the synthesized assignment still require further
  represented-list lowering; arbitrary unbounded sets are not assumed finite.
- Finite sets over unbounded element types can use membership bits for a
  certified metadata support. The compiler derives restrictions from subset
  constraints and follows producers such as list conversion, filters, images,
  and set operations. A computable linear order lets an opaque metadata Finset
  supply its support by sorting. Duplicate values read a canonical bit.
  Quantifiers, cardinality, and sums reuse the support proof. Signed folds
  reuse the circuit representing the accumulator when its evaluation is
  exposed by scalar reduction.
- A relation whose edges stay in a finite support can use closure over its
  supported subtype. The reflexive case includes equality outside the support.
  SimpleGraph reachability and component equality lower to relational closure,
  as do forward and backward steps in permutation orbits. The word closure
  indexes canonical rows once and reuses the indices in every update.
- Generated circuit helpers expose computed circuit operands as typed
  parameters. Parameters are ordered by dependencies, including dynamic word
  widths, and the abstracted body is kernel-checked before emission. An
  unsuccessful abstraction retains the original helper. Native circuit data
  passes through Lean's definitionally identity sharing primitive before the
  unchanged bitblaster, so its pointer equality shortcut can recognize shared
  copies. A duplicate-support closure encoding that exceeded 60 seconds before
  sharing produced 55 clauses in 53 ms afterward; this isolated encoding
  diagnostic is not a complete puzzle benchmark.
- Metadata Boolean operands specialize arbitrary unary truth tables before
  forcing symbolic circuit construction. Constant results avoid the suspended
  computation; identity and complement preserve it. `Thunk` keeps this lazy
  boundary through generated helper calls. The reusable evaluation theorem
  connects every case to the original Boolean operation.
- `BVInput` packs primary inputs into one word. Its relabeling theorem covers
  arbitrary total assignments and arbitrary variable/width labels. A guarded
  false atom handles out-of-range labels. `StdCNF` converts Std's CNF into the
  existing SAT language with soundness and completeness proofs, including
  partial models. It does not assume an unchecked reconstructed assignment.
  Runtime decoding caches the reified entry and its input-label offset, so
  reading each model bit does not reconstruct the AIG.
- `CNFReduction` provides checked observable equations for Std's unchanged
  Tseitin traversal. Its state constructor and raw representation stay private.
  `BitblastReduction` exposes operational equations for every constructor of
  Std's existing bitvector expression compiler, including all binary and unary
  operations. A proved constant-bit accessor handles arbitrary widths, values,
  indices, and input graphs without evaluating the vector loop's termination
  proof. These are proof interfaces to the existing compiler; its computations
  and native evaluation remain unchanged.
  `ReduceMeta` builds equality proofs from fixed-point equations, public
  Array/hash-map laws, and typed congruence. It transports dependent trailing
  arguments of recursors together and observes dependent field chains through
  a fixed result type. CNF traversal observes a dependent node's numeric index
  separately from its state and uses the graph invariant for the constant
  node. Other declarations use checked optional lookup; a shared Array bridge
  recovers bounded reads without evaluating their bounds proofs. Dependent
  arguments stay fixed while later independent arguments reduce in that fixed
  context. Public state equations expose clauses without opening the private
  traversal state. The refutation path still kernel-checks equality with
  the quoted CNF and its reported-UNSAT check before accepting a proof.
- `ReifiedBV` connects the source predicate, codec, and bitblaster semantics.
  `Compiled` uses the existing verified SAT solver and returns a certified
  decoded answer or a proof excluding every source value. Its Option view has
  reusable soundness, completeness, and exact `none` equivalence theorems.
  Parameterized answer programs and curried Meta solver specifications use
  this same contract; metadata need not itself have a finite type.
  Option-match specifications infer the source relation by unification with
  Option elimination, then apply the same compiled soundness/absence theorem.
  When product patterns or curried product quantifiers prevent that direct
  match, the compiler infers a candidate from the `some` case and proves the
  complete specification equivalent to the canonical contract. Constructor
  staging and product quantifier theorems discharge that equivalence while
  the solver is still an opaque local parameter. Candidate extraction alone
  never authorizes a solver; its full original specification must be proved.
  The older three-part specification continues to use the shared compiler.
  Additional interfaces extract candidate relations through logical binders
  and proposition constructors. Proof assembly uses the canonical soundness,
  completeness, absence, and result-classification contracts. It first proves
  a specification schema against an opaque solver and contract hypotheses,
  then instantiates that schema with the generated solver. This keeps program
  construction out of logical normalization. Reordered conjunctions,
  disjunctions, and equalities use a checked normalization proof rather than
  additional declaration-name recognizers. Each accepted candidate must prove
  the entire original specification; extraction alone is insufficient.
  Applied data helpers can be exposed up to a kernel matcher while preserving
  the original finite discriminator. Equality of an unbounded mapped result
  can then use that finite input. The new decision instance is reconstructed
  coherently with the expanded proposition, and a public reflection theorem
  connects it back to the caller's original decision. Tests cover mapped
  bounded options, empty payload types, and custom results in `Nat ⊕ Int`.
- Ordinary witnesses use the native solver as an oracle. The decoded primary
  bits are checked against the reflected source predicate, and its reflection
  theorem gives the original Lean proof. This also handles proof-dependent
  bounded quantifiers whose unbounded source formulation lacks a Decidable
  instance. No native proof axiom is introduced. Custom result wrappers are
  assembled from constructor metadata and the two certified answer branches.

Arithmetic shared with Grind:

- `Arith/Shared/NatExpr` owns primitive recognition and traversal. The legacy
  policy preserves the vendored Grind grammar and canonical-instance checks.
  `NatToInt` owns its original congruence-proof construction; the Cutsat adapter
  retains its variable cache, Fin conversion, bound facts, and sharing.
  The extended policy adds kernel forms, zero/successor, subtraction, and
  conditionals. Overridden instances must have the claimed primitive meaning.
- `NatWord` gives exact natural arithmetic. Addition and multiplication widen;
  subtraction saturates; division and modulo include Lean's zero cases.
  Conditional widths cover both branches. Fin values use a proved binary
  width bound. Literal and bounded symbolic powers have correctness theorems,
  including `0 ^ 0`. `BVWord` lowers these semantics into the bitblaster and
  supplies comparisons, symbolic finite reads, and finite metadata tables.
- `IntExpr` uses the same compositional recognition approach for integers.
  `IntWord` and `BVInt` prove widening signed addition, subtraction,
  multiplication, negation, conditionals, comparisons, and Nat/Int conversions.
  `IntSemantics` reduces Euclidean division and remainder to those primitives
  and natural arithmetic. Signed natural powers use the same proved
  magnitude and parity reductions. These proofs include negative operands and
  divisor zero; truncating signed bitvector division is not substituted for Lean's
  integer division.
  `BVIntDivision` lowers Euclidean division and remainder directly from their
  already translated operands and supplies reusable evaluation theorems.
  Nested quotients and remainders no longer re-expand the source operands
  through the scalar interpreter. The shared arithmetic grammar and Grind's
  legacy policy are unchanged by this lowering.
  The signed branches share one unsigned division or remainder network.
  Natural quotient and remainder results retain the dividend's width, using
  kernel-proved upper bounds that include divisor zero. A wider divisor
  therefore does not inflate the widths of subsequent scalar operations.
- Natural bitwise AND, OR, XOR, and shifts have compositional word proofs.
  BitVec construction from Nat/Int/Bool and symbolic bit reads use verified
  resize, sign-extension, shift, and extraction rules, including zero-width
  words and out-of-range reads. The shared arithmetic traversal exposes these
  operations only under its extended policy; the legacy grammar is preserved.
- The active `lynth_grind` wrapper still delegates to core Lean Grind. Its
  regressions test that wrapper; direct differential arithmetic tests exercise
  the extracted vendored traversal. Grind's search engine is unchanged.

Validation and measurements:

- `Compositional`, `PrimitiveFrontend`, `Arithmetic`, `ArithmeticLegacy`,
  `WordFrontend`, `SignedFrontend`, `DataFrontend`, `ConstructorFrontend`,
  `FoldFrontend`, `RuntimeDimensions`, `MetadataCases`, `SlotsFrontend`, and
  `SlotsComposition`, `FiniteSetFrontend`, `OptionSpecifications`, and
  `SequenceEquality`, `SequencePrimitives`, `ScalarFolds`, `FiniteFolds`,
  `NaturalBits`, `WordPrimitives`, `GuardedFrontend`, `VectorFrontend`,
  `ListFrontend`, `PredicateBounds`, `StructureGuards`, `PartialTables`,
  `ListSearchFrontend`, `BoundedListFrontend`, `PermutationFrontend`,
  `MetadataCaseComposition`, `FiniteSetOpaque`, `ScalarApplications`, and
  `QuantifierDomains`, `RefinedFunctions`, and `GuardedSums` use
  ordinary facade imports. They cover representation
  roundtrips, empty layouts, runtime
  parameters, SAT and UNSAT, shared arithmetic, symbolic powers and reads,
  proof-dependent guards, bounded structure fields, sums, options, indexed
  constructors, and runtime metadata folds. Arbitrary Boolean fold steps are
  compiled from their false/true accumulator rows. The fold correctness
  theorems quantify over arbitrary container length.
  List tests include SAT and UNSAT, empty inputs, cons/filterMap/append/sum,
  append with a nonempty right side, and ordered prefix stopping after filtering.
  Generic transported lists are checked under an arbitrary equality parameter.
  Finite-set tests cover runtime-size images, duplicate support, empty domains,
  conditional sets, and composed membership/cardinality. Option specifications
  cover curried metadata, dependent output types, and runtime `<`/`≤` guards.
  Metadata-coordinate tests exercise duplicate support and 32-element row
  constraints, both through a runtime parameter and as a closed metadata value.
  Recursive arithmetic callbacks handle metadata operands as well as complete
  expressions; tests include runtime powers nested inside division. Native
  metadata interfaces are preserved, and constructor reduction eliminates
  kernel-only recursion artifacts exposed by finite staging. Enum-selected
  collections exercise composed equality, inequality, and ordered predicates.
  Sequence tests cover nested equality, filtered reads with synthesized
  indices, conditional branches of different lengths, reversal, negative
  signed values, and out-of-range defaults for all four scalar interpreters.
  Fold tests include conditionals, division, filtering, signed recurrences,
  finite function states, mixed record states, and word states. All use the
  original default test limits.
  Consumer checks reject leaked compiler implementation names and unexpected
  axioms. Existing test limits and measured-budget comments are unchanged.
- The selected regression checkpoint before finite closure passed 73 direct FinDomain modules,
  nine nested Meta modules, and the selected arithmetic, bitvector, SAT, facade,
  readme, and tactic regressions at their existing budgets:
  `/tmp/lynth-meta-primitives-full-regression.log` (19,140 jobs).
  The non-Meta checkpoint before this extension is recorded separately in
  `/tmp/lynth-nonmeta-finalization-regression.log` (19,129 jobs) and
  `/tmp/lynth-nonmeta-finalization-checkpoint.json`.
  The new ordinary-import CNF interface checks output polarity, the atom-label
  offset, shared-gate traversal, dependent transport observations, arbitrary
  constant bits, private-state visibility, and proof axioms without changing
  budgets. Arbitrary-node lookup and the shared bounded-Array-read bridge are
  also checked through the ordinary facade.
- The subsequent expanded regression build passed 19,184 jobs, including
  CDCL, CDCL fuzzing, SAT, 73 direct FinDomain modules, 15 nested Meta modules,
  arithmetic, bitvectors, facade, readme, and tactic checks:
  `/tmp/lynth-meta-sat-inline-full-regression.log`.
  Six new Meta modules exercise 72 runtime assertions, ordinary imports, and
  the standard axiom whitelist. Their coverage includes both transitive
  closures, metadata and synthesized endpoints, duplicate and empty supports,
  primitive recursion with scalar/word/record states, lazy metadata control,
  nested images over unbounded types, guarded quantifiers, proposition records,
  logically reordered specifications, and mapped constructor results.
  No original fixture, heartbeat, recursion limit, or axiom guard was changed.
- The compositional list/metadata checkpoint passed 19,218 jobs in the same
  expanded regression scope, with 73 direct FinDomain modules and 19 nested
  Meta modules: `/tmp/lynth-meta-compositional-final-regression-v2.log`.
  Ten new Meta modules now pass 129 runtime assertions under their original
  default limits. The additional coverage includes variable-length lists,
  uniform list-valued and natural-valued tables, product field refinements,
  mapped optional endpoints, symbolic slicing, zipped adjacency predicates,
  extensional set relations, and proof-dependent metadata reads. Empty
  carriers, empty tables, zero capacities, SAT, and UNSAT remain covered.
  The import and axiom checks pass through the ordinary `import Lynth` facade.
  Original Meta fixture hashes remain unchanged; fixture execution results
  are measured separately from these regression assertions.
- The finite-support and closure extensions passed 19,234 jobs in the
  expanded regression build at the existing limits. The `FiniteSupports`
  module adds 22 runtime assertions covering unbounded signed labels, opaque
  metadata sets, empty and duplicate supports, signed sums, reflexivity outside
  a relation's support, graph components, and permutation orbits.
  The build log is `/tmp/lynth-finite-support-final-regression.log`.
  Another 48 seeded catalog cases agreed with exhaustive subset search.
  The unchanged Meta corpus passed 14/51 files at the 60-second cutoff.
  Ordinary Meta retained 10/13, and Meta Grilops rose from 3/38 to 4/38 with
  Outflight Entertainment, which also passed an isolated rerun. All baseline
  passes were retained. The results are in `/tmp/lynth-meta-nov25-final/results.json`.
  Hex Slitherlink synthesizes its solver declaration. The full fixture reaches
  the cutoff, and a native stage diagnostic spent its remaining time in CNF
  encoding. Worker samples after caching the closure indices show interpreted
  metadata computations, including bounded list decisions, during encoding.
- SAT profiling isolated a 57,288-clause generated instance. With Lake's native
  setup, encoding took about 2.2 seconds and SAT search about 8.2 seconds;
  raw `lake env lean` interpretation exceeded the 60-second diagnostic cutoff
  in search. These diagnostic modes remain separate from original-file corpus
  counts. Native sampling found trail undo/backjumping on the hot path.
  Inlining `Watch.popTrail` removes its helper call and temporary tuple from
  generated backjump code; its definition body, search order, traces, checker,
  and proof statements are unchanged. The earlier native sample was about
  8.7 seconds, so the timing difference is modest rather than a broad solver
  scalability claim.
- Meta list composition is checked in
  `Test/FinDomain/Meta/FlatMapComposition.lean` through ordinary `import Lynth`.
  The tests synthesize Option-returning solver families and certified
  solution-or-UNSAT functions for runtime dimensions. Boolean and numeric
  payloads, nested flattening, captured synthesized state, satisfiable and
  unsatisfiable cases, and zero-sized allocations share the same compiler.
  Three solver families pass 14 runtime assertions under the default limits.
  The generated declarations also pass the existing standard-axiom check.
  The Meta scope includes all 38 files in
  `TestFailures/FinDomain/Meta/Grilops`, alongside the 13 ordinary Meta files.
  The full-scope baseline in
  `/tmp/lynth-meta-complete-baseline/results.json` passes 12/51 files:
  10/13 ordinary Meta and 2/38 Meta Grilops. Knights Tour and Lights Out
  retain their exact axiom-output mismatches; partial Sudoku retains its
  original heartbeat failure. No fixture or limit was changed.
  `Scripts/Bench/Finite/MetaCorpus.py` runs this recursive scope and reports
  ordinary Meta and Meta Grilops separately. It checks fixture hashes and
  counts admission warnings as failures.
  Four further ordinary-import Meta modules check direct Option decisions,
  set cardinalities, indexed constrained outputs, and finite sums through
  36 runtime assertions. They include SAT and UNSAT, zero-sized domains,
  duplicate supports, finite function equality, nested function applications,
  signed weights, and modular bitvector overflow at metadata widths, including
  width zero. A further declaration checks sums with a metadata-supplied
  Boolean additive instance. All four modules check the standard axiom
  whitelist and ordinary facade under their default limits.
  Runtime logical reflection preserves bitvector equality as a typed primitive;
  its word compiler compares operand circuits directly instead of enumerating
  every possible word. The older Boolean frontend retains its previous policy.
  The subsequent full original-fixture run is recorded in
  `/tmp/lynth-meta-complete-after-primitives/results.json`: 12/51 passing,
  with all baseline passes retained and no new complete file passes. Ordinary
  Meta remains 10/13; Meta Grilops remains 2/38 (Aquarium and Skyscraper),
  with 30 failures and six external timeouts. Shikaku and Greater Than Killer
  Sudoku now reach the external cutoff instead of their earlier unsupported
  layout/interface failures; they are still counted as nonpassing. Fixture
  hashes remained unchanged and no admission warning was accepted. The new
  primitive tests establish compositional features, not almost-all Grilops
  coverage or end-to-end scalability.
  Separate declaration-only diagnostics preserve the original solver types,
  definitions, ordinary `import Lynth`, and `by lynth`. Both now pass at the
  default limits: Shikaku in 15.920 seconds and Greater Than Killer Sudoku in
  13.863 seconds (two concurrent processes). These exclude example execution
  and are not corpus passes. Their source copies, logs, and exact scope are
  recorded in `/tmp/lynth-meta-frontdeclarations.json`. Declaration support
  is established separately; the complete example executions still need
  further profiling and scaling work.
  The generated scalar sample at seed 73 and depth 2 passed eight expressions
  and 65 independent exhaustive checks. The seed 19 nested signed-division
  example now completes all ten checks within the same 60-second cutoff that
  previously expired on its first unattainable target. The larger seed 19
  sample still reaches the 180-second cutoff later; tracing confirms that
  the later expression's word translation and compiled relation construction
  complete quickly. That batch is not counted as passing. The generator and
  reproduction instructions are in `Scripts/Bench/Finite/README.md`.
  A fresh seed 97 at depth 2 passed eight further expressions and 73 exhaustive
  checks after adding encoded application and its progress guard.
- The direct legacy comparison covers 44 expressions, including exact
  expression/proof outputs and callback order, followed by kernel checking.
  All 293 unchanged Grind files passed the documented harness flags
  `-Dlinter.all=false -DElab.inServer=true` at a separate 60-second wall cutoff.
  Results after adding bitwise primitives:
  `/tmp/lynth-grind-after-natural-bits/results.json` (293/293 passing).
- The latest complete frozen corpus measurement is
  `/tmp/lynth-word-corpus-v16/results.json`: SmallBench 52/75;
  TestFailures/FinDomain 16/100, including ordinary and Meta Aquarium, ordinary
  and Meta involutive machines, and Meta Skyscraper. All
  passes from v15 are retained. The additional pass exercises an empty
  constrained option payload. The synthesized list index case remains passing.
  All 24 SmallBench passes from v6 are retained,
  with 28 additional passes. The baseline was 10/75 and 0/100.
  Twelve Grilops files hit the external 60-second wall cutoff; no SmallBench file did.
  Lights Out again completes its two computational checks; its original strict
  axiom guard remains failing. Other FinDomain axiom-message failures also
  remain unchanged. Original corpus
  files and guards remain unchanged. Passing Meta cases include bounded counters,
  subset sums, counter transitions, custom enums, distance codes, finite group
  tables, dependent allocation, indexed bits, and shallow tree classifiers.
  The original Aquarium files and Meta Skyscraper pass their reference-solution
  and contradictory checks. This establishes three Grilops file passes, without
  an almost-all coverage or scalability claim.
- A mixed signed witness compiled 24 primary bits into 3,537 clauses and was
  kernel-certified at the default limits. Backend-only measurements in
  `Scripts/Bench/Finite/README.md` include a 65,536-node easy XOR chain. They
  exclude source reification and generated proof checking and do not establish
  large-Grilops scalability.

Remaining work:

- Further bounded recursion and dependent fields require additional typed layouts
  and certified bounds. General dependent constructor
  payloads, genuinely dependent recursion, and structures with data fields that
  depend on earlier field values exceed the currently derived automatic representations.
  Supports, function layouts, and validity reflection share a recursive
  derivation hook. Further constraints requiring dependent layouts or bounded
  recursion remain incomplete. Opaque function tables can be
  exponentially large in the size of a higher-order argument; their full
  extensional support is inherent to an arbitrary opaque function.
- Finset outputs over unbounded types require a provable bound and a
  computable source of support. Maps, graph cycle and walk interfaces, and
  all-solution enumeration need further compositional bridges and
  completeness proofs. Graph connectivity and permutation orbits already
  share the relational closure compiler.
- List layouts still need further primitives and general dependent or recursive
  state layouts. Flattening whose inner allocation varies with its callback
  payload needs further bound derivation. Prefix lowering and metadata sharing need larger end-to-end
  measurements before claiming scalability on the Grilops corpus.
- Ordinary closed refutations are incomplete. The prototype kernel-checks its
  proposed certificates. Public traversal equations and a proof-producing
  reduction layer now prove complete quoted CNF equality for a constant
  bitvector expression through relabeling and input guarding, complement,
  input bits, extraction from appended words, and an AIG with a shared gate.
  The composition probes compare against evaluated CNFs and kernel-check the
  entire resulting equality; a proof of partial reduction does not count.
  Some cached AIG/control compositions still fail to
  normalize completely or exhaust resources. This is not a complete CNF/certificate
  replay implementation; an oracle's UNSAT result never counts as a proof by
  itself.
  One- and three-bit XOR and three-bit addition probes still stop before
  complete CNF normalization under their original default limits. Function
  bodies now wait for arguments instead of expanding unused symbolic branches;
  these probes return an incomplete result within the budget. Primitive
  equation coverage does not yet establish complete proof reconstruction for
  every composition, even at small widths.
- Akari now proceeds beyond earlier finite-support and membership failures,
  but general symbolic list operations and recursion remain incomplete.
  Source normalization and runtime metadata sharing still need improvement.
  Exact symbolic exponentiation may require
  exponentially many output bits. No test limit is raised to conceal these
  issues.
- The original Meta Star Battle file passed in the November 24 baseline
  replay alongside Aquarium and Skyscraper. Larger probes can still exhaust
  recursion or wall time. The baseline covers 13/51 Meta files overall,
  including 3/38 Meta Grilops files under the 60-second cutoff.
- An isolated fixed-size composite read diagnostic at
  `/tmp/lynth-closed-symbolic-read-diagnostic.lean` exhausts its default
  heartbeat budget in an older answer path before reaching the word compiler.
  Its runtime-dimension counterpart passes; this dispatcher limitation is
  still open. No heartbeat limit was changed.
- The original arbitrary-size Lights Out program now compiles and its 5×5 and
  8×8 computational checks pass. Its exact axiom guard still fails: the current
  proof additionally uses Classical.choice and Quot.sound. That check is
  unchanged, and the file is not counted as passing.

The computational SAT checker, native solver, and native evaluation remain
unchanged. Generated certificates apply reusable Array/checker compatibility
lemmas. Unsupported inputs and exhausted resources remain inconclusive.
