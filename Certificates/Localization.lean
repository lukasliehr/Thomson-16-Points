module
public import Certificates.Typed.Named
public import Certificates.Typed.Outer
public import Certificates.Inner.Sharp

/-!
# Reduction to contact graph coverage

This implication has no energy-certificate hypotheses. The geometric
classification of the contact graphs of minimizers is a separate premise.
-/
@[expose] public section
namespace N16
open Graph Zonal.Proofs

theorem penalty_of_enumeration (h : Enumerates extended) : PenalizedLocalization :=
  penalty_of_catalogue (catalogue_of_extended h additional_bounds)
    (fun _ hx => hx.capped) unlisted_bounds Typed.named_bound Typed.outer_bound Inner.sharp

theorem thomson16_of_enumeration (h : Enumerates extended) : Thomson16 :=
  thomson16_of_penalty (penalty_of_enumeration h)

#print axioms thomson16_of_enumeration
end N16
