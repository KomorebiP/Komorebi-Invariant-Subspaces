#!/usr/bin/env python3
"""Reproduce the continuous manuscript from the frozen version-1.0.0 papers.

This is an editorial assembly script, not part of the mathematical verification.
The primary editable source is manuscript/Komorebi_Invariant_Subspaces_Complete.tex.
Running this script replaces that source with the recorded editorial assembly.
Author: Komorebi P.
"""
from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OLD = ROOT / "verification/archived/release-1.0.0/manuscript"
OUT = ROOT / "manuscript/Komorebi_Invariant_Subspaces_Complete.tex"


def once(text: str, old: str, new: str) -> str:
    if text.count(old) != 1:
        raise ValueError(f"Expected exactly one match: {old[:100]!r}")
    return text.replace(old, new, 1)


def between(text: str, first: str, last: str) -> str:
    return text[text.index(first):text.index(last)]


def digest(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def mathematical_expressions(text: str) -> list[str]:
    matches = re.finditer(r"\\\((.*?)\\\)|\\\[(.*?)\\\]", text, flags=re.S)
    return [re.sub(r"\s+", "", m.group(1) if m.group(1) is not None else m.group(2))
            for m in matches]


def subsequence(needle: list[str], haystack: list[str]) -> bool:
    it = iter(haystack)
    return all(any(value == wanted for value in it) for wanted in needle)


main = (OLD / "Komorebi_Invariant_Subspaces.tex").read_text()
half = (OLD / "Komorebi_Coupled_Nilpotent_Blocks.tex").read_text()
atomic = (OLD / "Komorebi_Atomic_Sequence_Spaces.tex").read_text()

preamble = main[:main.index(r"\title{")]
preamble = once(preamble,
    "pdftitle={Dense polynomial orbits and the invariant subspace problem on Lp, lp, and c0}",
    "pdftitle={Dense polynomial orbits and invariant subspaces on Lebesgue and sequence spaces}")
preamble = once(preamble, r"\usepackage{booktabs,tabularx}",
    "\\usepackage{booktabs,tabularx}\n\\usepackage{enumitem}\n\\usepackage{xurl}\n"
    "\\setlist{leftmargin=*}\n"
    "\\providecommand{\\tightlist}{\\setlength{\\itemsep}{0pt}\\setlength{\\parskip}{0pt}}\n"
    "\\allowdisplaybreaks[2]\n\\setcounter{tocdepth}{1}")

front = r"""\title{Dense polynomial orbits and invariant subspaces\\
on Lebesgue and sequence spaces}
\author{Komorebi P.}
\date{December 7, 2026\\[.3em]{\small Unified manuscript edition, version 1.1.0}}
\begin{document}
\maketitle

\begin{abstract}
We construct a positive real operator on \(L^1(0,1)\) whose restrictions
and complexification are compatible quasinilpotent contractions on
\(L^p(0,1)\) for every \(1\le p\le\infty\). Every nonzero vector has
a polynomial orbit dense in norm at finite exponents and dense in the
weak star topology at infinity; the latter operator is weak star
continuous. Weighted matrix estimates control the \(L^1\) and
\(L^\infty\) norms simultaneously. We then give a signed coupled-block
construction of a compatible family on real and complex
\(L^p(0,\infty)\), \(1\le p<\infty\), and a complete atomic recurrence
on real and complex \(\ell^p\) at finite exponents and on \(c_0\).
The atomic operators are chosen separately for each exponent and
field. Banach transposition supplies the weak star endpoint on
\(\ell^\infty\). The three constructions are presented in full,
with their finite interpolation and alternative dense-power inputs
identified. We give the correspondence with the Lean formalizations
in two pinned environments and state the scope of the exact finite
Python checks.
\end{abstract}

\tableofcontents
\clearpage

"""

interval = between(main, r"\section{Introduction}", r"\section{Sequence spaces}")
interval = once(interval,
    r"the common matrix construction of \cite{komorebi} gives a second",
    r"the common matrix construction in Section~\ref{sec:halfline} gives a second")
interval = once(interval,
    r"common choice of approximating matrices in \cite{komorebi}. The partitions",
    r"common choice of approximating matrices in Section~\ref{sec:halfline}. The partitions")
interval = once(interval,
    "Table~\\ref{tab:results} places the theorem alongside the results for\n"
    "sequence spaces and for the positive real axis.",
    "Table~\\ref{tab:results} summarizes this theorem together with\n"
    "Theorems~\\ref{thm:halfline} and~\\ref{thm:atomic} below.")
orientation = r"""\subsection{Organization and local notation}
Sections~\ref{sec:positive-finite}--\ref{sec:pair} prove the positive
interval theorem. Section~\ref{sec:halfline} gives the complete signed
half-line construction. Section~\ref{sec:sequence} gives the atomic
recurrence, and Section~\ref{sec:transfer} supplies the alternative
realification argument and the weak star transfer. The correspondence
with the formal proofs is given in Section~\ref{sec:verification}.

The stage parameters and matrix symbols are local to each construction.
In particular, the weighted unit ball
\(\mathcal I_{\F}(t,w)\) of Section~\ref{sec:positive-finite}, the
chosen-\(p\) unit ball \(\mathcal I_1(t)\) of
Section~\ref{sec:halfline-finite}, and the full order-two ideal
\(I_2(A)=A^2\F[A]\) of Section~\ref{sec:atomic-finite} have different
norm conventions. Each is defined where it is used. Matrices act on
column vectors, and operator norms are induced by the stated vector
norms. The three constructions also use different realizations of
finite matrices on their limiting spaces; those realizations are
specified separately.

"""
interval = once(interval, r"\section{The weighted finite successor}",
    orientation + r"\section{The weighted finite successor}\label{sec:positive-finite}")
interval = once(interval, r"\section{Realization on the unit interval}",
    r"\section{Realization on the unit interval}\label{sec:interval-realization}")

half_statement = between(half, r"\section*{Theorem}", r"\section{Real blocks and simultaneous norm bounds}")
half_statement = half_statement.replace("\\section*{Theorem}\n\n", "", 1)
statement, half_intro = half_statement.split("\n\n", 1)
half_intro = once(half_intro,
    r"\href{https://hexagonmath.org/pdf/2612.00240v1}{Anthropic's construction}.",
    r"See \cite{anthropic}.")
half_open = r"""\section{Compatible operators on the half-line}\label{sec:halfline}
The matrix symbols and stage parameters in this section are independent
of those in the positive interval construction. The family constructed
here is signed; no positivity assertion is made.

\begin{theorem}[Simultaneous half-line construction]\label{thm:halfline}
""" + statement + "\n\\end{theorem}\n\n" + half_intro

half_proof = between(half, r"\section{Real blocks and simultaneous norm bounds}", r"\section{Lean formalization}")
half_sections = [
    ("Real blocks and simultaneous norm bounds", "sec:halfline-grid"),
    ("Finite separation and independent endpoint actions", "sec:halfline-finite"),
    ("A single tower on a common function space", "sec:halfline-tower"),
    (r"Separation on the limit, including the \(L^1\) endpoint", "sec:halfline-limit"),
]
for title, label in half_sections:
    rendered = title.replace(r"\(L^1\)", r"\texorpdfstring{\(L^1\)}{L1}")
    half_proof = once(half_proof, "\\section{" + title + "}",
        "\\subsection{" + rendered + "}\\label{" + label + "}")
half_proof = once(half_proof, "from §2.", r"from Section~\ref{sec:halfline-finite}.")
half_proof = once(half_proof,
    r"\href{https://github.com/KomorebiP/The-Komorebi-Program/blob/05399dfff2f86cd319351edd090df2ff3913fe3f/papers/paper-ii/editable/traditional/Paper_II_Traditional_Final.tex\#L2212-L2280}{Komorebi Paper II, power and polynomial defect bounds}",
    r"\cite[power and polynomial defect bounds]{paperii}")
half_proof = once(half_proof,
    r"These are the summable-tail estimates in each \(L^p\) operator norm.",
    r"These are the summable-tail estimates in each \(L^p\) operator norm; see also \cite[Theorem~KS71]{space}.")
half_proof = once(half_proof,
    r" \href{https://github.com/KomorebiP/The-Komorebi-Program/blob/68eac89310fa81448ae11439a6b1fc6dc592e716/monographs/komorebi-space/source/chapters/05c_iteration.tex\#L13-L39}{Komorebi Space, summable-movement theorem}.", "")
half_proof = once(half_proof,
    r"Badea and Nayak also give this argument for complex Hilbert space. \href{https://hexagonmath.org/pdf/2612.00458v1\#page=40}{Badea, §8} and \href{https://hexagonmath.org/pdf/2612.00541v1}{Nayak, Corollary 5.6}.",
    r"Badea \cite[Theorem~8.3]{badea} and Nayak \cite[Corollary~5.6]{nayak} also give this argument for complex Hilbert space.")
transport = r"""\subsection{Transport to the unit interval}\label{sec:halfline-transport}
The individual statement on \(L^p(0,1)\) follows by the isometric
change of variables
\[
 (U_pf)(s)=(1+s)^{-2/p}f\bigl(s/(1+s)\bigr)
\]
from \((0,1)\) to \((0,\infty)\). The simultaneous statement in
Theorem~\ref{thm:halfline} refers to the common half-line model.
The real Hilbert-space assertion follows from the \(p=2\) case and
a real linear isometry.

"""

atomic_statement = between(atomic, "For each fixed", "This written proof uses")
atomic_statement = atomic_statement.replace("weak-*", "weak star")
atomic_open = r"""\section{Operators on atomic sequence spaces}\label{sec:sequence}
We now use counting measure. The stage indices and auxiliary norms in
this section are independent of the interval and half-line schedules.
The operators are chosen separately for each exponent and scalar field.

\begin{theorem}[Sequence spaces]\label{thm:atomic}
""" + atomic_statement.strip() + r"""
\end{theorem}

The proof uses the signed finite grid of
Sections~\ref{sec:halfline-grid}--\ref{sec:halfline-finite} and the
weighted recurrent-target method of CoolRmal~\cite{lin}. Its finite
interpolation input is the theorem
\path{TransitiveOperators.exists_interpolation} at the pinned revision
specified in the bibliography. We give the full atomic recurrence
with a zero reference middle and explicit power and polynomial budgets.
The weak star endpoint is proved in Section~\ref{sec:dual}.

"""
atomic_proof = between(atomic, r"\section{The finite input}", "For the remaining endpoint let")
atomic_proof = atomic_proof.replace(r"\section{", r"\subsection{")
atomic_proof = once(atomic_proof, r"\label{the-finite-input}", r"\label{sec:atomic-finite}")
atomic_proof = once(atomic_proof,
    r"\label{atomic-coordinates-and-construction-of-the-fields}", r"\label{sec:atomic-fields}")
atomic_proof = once(atomic_proof,
    r"\label{one-limiting-operator-and-access-to-its-polynomial-orbits}", r"\label{sec:atomic-limit}")
atomic_proof = once(atomic_proof, r"\label{the-group-estimate}", r"\label{sec:atomic-group}")
atomic_proof = once(atomic_proof, r"\label{the-weights-and-conclusion}", r"\label{sec:atomic-weights}")
atomic_proof = once(atomic_proof,
    "\\href{Komorebi_Coupled_Nilpotent_Blocks.pdf}{Signed finite grid and\nendpoint actions}",
    r"The signed grid and endpoint actions were established in Sections~\ref{sec:halfline-grid}--\ref{sec:halfline-finite}.")
atomic_proof = once(atomic_proof,
    "\\href{https://github.com/CoolRmal/transitive-operators/blob/370686330be62860af62527c9f4aa1683fb56afe/TransitiveOperators/SeqSpace/Interpolation.lean\\#L433-L450}{Interpolation\ntheorem}",
    r"See \cite[\texttt{SeqSpace/Interpolation.lean}]{lin}.")
atomic_proof = once(atomic_proof,
    "\\href{https://github.com/CoolRmal/transitive-operators/blob/370686330be62860af62527c9f4aa1683fb56afe/TransitiveOperators/SeqSpace/Weights.lean\\#L9-L26}{Weight\ncertificates}",
    r"See \cite[\texttt{SeqSpace/Weights.lean}]{lin}.")
atomic_proof = once(atomic_proof,
    "The first inequality holds for \\(\\|z\\|\\le m+2\\), and the second\nholds for all \\(z,z'\\):",
    "Write \\(\\Delta F=F(z)-F(z')\\). The first inequality holds for\n"
    "\\(\\|z\\|\\le m+2\\), and the second holds for all \\(z,z'\\):")
atomic_proof = once(atomic_proof,
    "the slot norm, independently of \\(D\\). With the grid basis and tiny",
    "the slot norm, independently of \\(D\\). Here \\(P_-,P_+\\) are the\n"
    "first- and last-slot projections, respectively. With the grid basis and tiny")
atomic_proof = once(atomic_proof,
    "support is disjoint from \\(F_{d^2}(A_{m+1})\\). The values lie in the",
    "support is disjoint from \\(F_{d^2}(A_{m+1})\\), where \\(d=\\dim E_m\\).\n"
    "The values lie in the")
atomic_close = r"""The finite-exponent constructions choose their operators separately
for each sequence-space norm and scalar field. The remaining
\(\ell^\infty\) assertion of Theorem~\ref{thm:atomic} follows from
the transpose argument in Section~\ref{sec:dual}.

"""

transfer = between(main, r"\subsection{Real sequence spaces", r"\section{Proof dependencies and verification}")
transfer = once(transfer,
    r"\subsection{Real sequence spaces and \texorpdfstring{\(c_0\)}{c0}}",
    r"\subsection{Realification and the alternative \texorpdfstring{\(c_0\)}{c0} input}\label{sec:realification}")
transfer = once(transfer,
    r"\subsection{The dual of \texorpdfstring{\(\ell^1\)}{l1}}",
    r"\subsection{The dual of \texorpdfstring{\(\ell^1\)}{l1} and the weak star endpoint}\label{sec:dual}")
transfer_open = r"""\section{Realification and weak star transfer}\label{sec:transfer}
The direct atomic recurrence has just supplied the finite-exponent
and \(c_0\) conclusions. We record the alternative inputs used by
their formal real and \(c_0\) existence proofs, and then prove the
weak star endpoint by transposition. The symbols in these reductions
are local to this section.

"""
obstruction = r"""\subsection{The topology at the bounded endpoints}\label{sec:endpoint-topology}
On any nonseparable Banach space, the norm-closed linear span of the
forward iterates of a nonzero vector is separable and is a proper
nonzero norm-closed invariant subspace. Consequently, norm cyclicity
is impossible on \(L^\infty(0,1)\) and \(\ell^\infty\).
The endpoint conclusions in Theorems~\ref{thm:main} and~\ref{thm:atomic}
use the weak star topologies of the stated predual pairings.

"""

half_formal = between(half, r"\section{Lean formalization}", r"\section*{Scope and verification}")
half_formal = once(half_formal, r"\section{Lean formalization}",
    r"\subsection{The formal half-line argument}\label{sec:formal-halfline}")
half_formal = once(half_formal, "in Section 4.", r"in Section~\ref{sec:halfline-limit}.")

verification_open = r"""\section{Proof dependencies and verification}\label{sec:verification}
\subsection{Written proofs and formal statements}
Theorem~\ref{thm:main} is proved in
Sections~\ref{sec:positive-finite}--\ref{sec:pair};
Theorem~\ref{thm:halfline} is proved in Section~\ref{sec:halfline};
and the atomic construction of Theorem~\ref{thm:atomic} is proved in
Section~\ref{sec:sequence}, with its weak star endpoint in
Section~\ref{sec:dual}. The positive interval and signed half-line
families are simultaneous in their respective exponent ranges.
The atomic operators are chosen separately for each exponent and field.

The positive finite companion follows Tradacete~\cite{tradacete}.
The signed blocks and splitting build on the polynomial method of
Claude and Anthropic~\cite{anthropic}. The atomic recurrence uses
CoolRmal's finite interpolation and weighted sequence-space
development~\cite{lin}. The two-slot real formulation and the dual
estimate in Section~\ref{sec:halfline} supply the real construction
and the \(L^1\) endpoint. Badea's discussion of the obstruction for
all-real scalar multipliers is in \cite[Section~9c]{badea}.

The source release contains two separate Lean environments. The
Lebesgue development uses Lean 4.34.1 with Mathlib revision
\path{d13f23b723b8a846827a245b89c10fc7d3f11612}. The atomic development
uses Lean 4.37.0-rc2 with Mathlib revision
\path{0c200c9b54fe785fbaeea52be8f47c60245788bc} and the exact upstream
revision in \cite{lin}. Shared finite-grid sources are recompiled in
the atomic environment.

The declaration for the positive interval theorem is
\path{KomorebiLp.PositiveTheorem.positive_simultaneous_lp}.
The half-line conclusions are expressed by
\path{KomorebiLp.CommonLimits.operator_spec},
\path{KomorebiLp.CommonLimits.agrees}, and
\path{KomorebiLp.CommonLimits.restricts_real}.
The theorem map in the source release identifies the full statement
structures, scalar fields, topologies, and source files.

"""
verification_close = r"""\subsection{Atomic formalization and alternative inputs}
The complex signed recurrence at finite exponents is represented by
\path{KomorebiAtomicSignedCertificate.lean}. Its final declarations
\path{KomorebiAtomic.exists_signed_seqLp} and
\path{KomorebiAtomic.exists_signed_seqLp_dense_polynomial_orbits}
construct the weighted stage certificate internally. The general
certificate interfaces alone are conditional abstractions.

The finite interpolation input is
\path{TransitiveOperators.exists_interpolation} at the pinned revision
of \cite{lin}; the order-two adapter is included as
\path{lean-atomic/KomorebiOrderTwoInterpolation.lean}.
The real finite-exponent and real \(c_0\) formal existence proofs use
the upstream dense-power theorem and the realification of
Section~\ref{sec:realification}. The complex \(c_0\) formal proof
uses the upstream null-sequence theorem and normalization. Thus the
direct real and \(c_0\) signed arguments in Section~\ref{sec:sequence}
and their formal existence proofs have different dependency paths.
The weak star formal proofs use the corresponding \(\ell^1\) operators
and their Banach transposes, as in Section~\ref{sec:dual}.

\subsection{Verification records and finite computation}
The accompanying December 7, 2026 source release contains successful
fresh replay records for both environments. The Lebesgue replay
checks 103 local modules and prints 157 axiom records; the atomic
replay checks 55 local modules and prints 63 axiom records.
Their 32 shared sources are checked under both compilers, so the two
replays cover all 126 packaged Lean files. The printed axiom sets
contain only \path{propext}, \path{Classical.choice}, and
\path{Quot.sound}. The atomic replay also checks the signed-grid
dependencies of the final complex finite-exponent theorem.

The unified edition changes exposition and organization. Its Lean
and finite Python execution sources are unchanged from those recorded
runs. The source package supplies exact commands, pinned manifests,
source hashes, raw logs, and separate records for the present
manuscript build and proofreading.

The Python companion uses exact rational arithmetic and certified
rational enclosures for square-root expressions. Its eight finite
suites check weighted matrix endpoints, atomic coordinate charts,
group weights, disjoint readings, polynomial perturbation budgets,
earlier obstruction examples, signed successors at old dimensions
\(1,2,3,4\), and positive companions at old dimensions \(1,2,3\).
The signed cases include the first nonzero order-two ideal at \(d=3\).
Eight arithmetic benchmarks are also included. Every suite and
benchmark passed in the recorded run, and a separate internal review
lane reran the stable implementation successfully.

Each computation states its finite domain. The checks do not
construct the limiting infinite operators, compute the abstract
compactness margin, or prove dense orbits by sampling. The written
arguments and the formal proof terms carry the infinite-dimensional
conclusions. The manuscript uses no computational premise in its
written proofs.

\paragraph{Authorship and review.}
The manuscript and project-specific additions are presented under
the name Komorebi P. AI assistance was used in preparation and review.
The accompanying records describe the checks performed; they do not
represent external peer review or a determination of priority.

"""

bibliography = r"""\begingroup
\small
\raggedright
\begin{thebibliography}{9}
\setlength{\itemsep}{5pt}
\bibitem{anthropic} Claude, Anthropic.
\emph{A counterexample to the invariant subspace problem on \(\ell^2\)}.
\href{https://hexagonmath.org/2612.00240v1}{Preprint}, 2026.
\bibitem{tradacete} Pedro Tradacete.
\emph{A positive operator on \(L^2[0,1]\) without nontrivial closed
invariant subspaces}.
\href{https://hexagonmath.org/2612.00658v1}{Preprint}, 2026.
\href{https://github.com/pedrotradacete/InvariantSubspacePositiveOperators/tree/b11b1dedded21cfb798c612180bd9423eb8c4a70}{Accompanying Lean source}, revision
\path{b11b1dedded21cfb798c612180bd9423eb8c4a70}.
\bibitem{lin} CoolRmal.
\emph{Transitive operators on classical Banach spaces: prescribed
spectra, inversion, dense orbits and norm closure}.
\href{https://github.com/CoolRmal/transitive-operators/tree/370686330be62860af62527c9f4aa1683fb56afe}{Lean formalization}, 2026, revision
\path{370686330be62860af62527c9f4aa1683fb56afe}.
Finite interpolation: \path{TransitiveOperators/SeqSpace/Interpolation.lean};
weighted recurrence: \path{TransitiveOperators/SeqSpace/RecordCyclic.lean};
dense-power inputs: \path{TransitiveOperators/SeqSpace/HypTargets.lean}.
\bibitem{paperii} Komorebi P.
\emph{Projector-Resolved Seed Calculus II: Refinement Towers, Weighted
Transfer, and Integral Separation of Operator Packets}.
Traditional final edition, October 5, 2026.
\href{https://github.com/KomorebiP/The-Komorebi-Program/blob/05399dfff2f86cd319351edd090df2ff3913fe3f/papers/paper-ii/editable/traditional/Paper_II_Traditional_Final.tex\#L2212-L2280}{Power and polynomial defect bounds}, revision
\path{05399dfff2f86cd319351edd090df2ff3913fe3f}.
\bibitem{space} Komorebi P.
\emph{Komorebi Space}, iteration chapter, Theorem KS71.
\href{https://github.com/KomorebiP/The-Komorebi-Program/blob/68eac89310fa81448ae11439a6b1fc6dc592e716/monographs/komorebi-space/source/chapters/05c_iteration.tex\#L13-L39}{Pinned source}, 2026, revision
\path{68eac89310fa81448ae11439a6b1fc6dc592e716}.
\bibitem{badea} Catalin Badea.
\emph{A Hilbert space operator without non-trivial closed invariant
subspaces: The coupled-block construction explained}.
\href{https://hexagonmath.org/pdf/2612.00458v1}{Preliminary version}, 2026.
\bibitem{nayak} Soumyashant Nayak.
\emph{From cyclic nilpotents to a transitive operator on Hilbert space}.
\href{https://hexagonmath.org/pdf/2612.00541v1}{Preprint}, 2026.
\end{thebibliography}
\endgroup
\end{document}
"""

document = (preamble + front + interval + half_open + half_proof + transport
            + atomic_open + atomic_proof + atomic_close
            + transfer_open + transfer + obstruction
            + verification_open + half_formal + verification_close + bibliography)
OUT.parent.mkdir(parents=True, exist_ok=True)
OUT.write_text(document)

protected = [
    ("positive_interval_proof", between(main, r"\section{The weighted finite successor}", r"\section{Sequence spaces}"), interval),
    ("halfline_theorem", statement, half_open),
    ("halfline_complete_proof", between(half, r"\section{Real blocks and simultaneous norm bounds}", r"\section{Lean formalization}"), half_proof),
    ("atomic_finite_and_infinite_proof", between(atomic, r"\section{The finite input}", "For the remaining endpoint let"), atomic_proof),
    ("realification_and_full_adjoint_proof", between(main, r"\subsection{Real sequence spaces", r"\section{Proof dependencies and verification}"), transfer),
    ("formal_halfline_reweighting", between(half, r"\section{Lean formalization}", r"\section*{Scope and verification}"), half_formal),
]
checks = []
for name, source, combined in protected:
    before, after = mathematical_expressions(source), mathematical_expressions(combined)
    passed = subsequence(before, after)
    checks.append({"block": name, "source_math_expressions": len(before),
                   "combined_math_expressions": len(after),
                   "source_expressions_preserved_in_order": passed})
    if not passed:
        raise RuntimeError(f"A mathematical expression changed in {name}; inspect the assembly")
record = {
    "status": "passed", "edition": "1.1.0", "output": OUT.relative_to(ROOT).as_posix(),
    "output_sha256": digest(document),
    "source_sha256": {p.name: digest(p.read_text()) for p in
                       [OLD / "Komorebi_Invariant_Subspaces.tex", OLD / "Komorebi_Coupled_Nilpotent_Blocks.tex", OLD / "Komorebi_Atomic_Sequence_Spaces.tex"]},
    "protected_blocks": checks,
    "explicit_mathematical_notation_additions": ["Delta F = F(z) - F(z') before the atomic field inequalities.", "P_- and P_+ explicitly identified as the first- and last-slot projections.", "d = dim E_m specified at the new-field range condition."],
    "proof_scope": "All three full constructions retained. The duplicated main atomic overview is replaced by the full atomic proof. The short atomic transpose summary is replaced by the fuller existing main transpose proof; the norm-separability obstruction and separate-operator qualifier are retained.",
    "limitation": "Expression preservation checks TeX math tokens up to whitespace in the listed blocks. It is not a proof audit or a complete semantic equivalence check; separate reviewers inspect the integration.",
}
evidence = ROOT / "verification/current/manuscript-assembly.json"
evidence.parent.mkdir(parents=True, exist_ok=True)
evidence.write_text(json.dumps(record, indent=2) + "\n")
print(f"Assembled {OUT.name}; {len(document.splitlines())} source lines; six protected mathematical blocks checked.")
