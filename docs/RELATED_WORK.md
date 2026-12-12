# Related work

This survey places the protocol formalized here next to published work, patents, products and
existing machine-checked proofs. **It is not a legal opinion, and it does not establish novelty
or patentability.** The search used open sources. "Not found" means "not found in what was
examined", not "does not exist".

Source markers:

- **[r]**: the page or file was opened and read.
- **[a]**: only an abstract or a bibliography entry was seen.
- **[u]**: not verified: seen only in search results, in the reference list of another work, or
  recalled from memory.

The technology compared (the tables refer to these items):

1. **Round.** Alice chooses a key and `m` masks. The masks go over `m` channels; the XOR of the
   key with all masks goes over the last one. The tag `hash k key ⊕ pad` is sent in the open. Bob
   adds the packets, checks the tag and answers in the open "accepted" or "rejected".
2. **Session.** One hash key per session. After an accepted round, the low `w` bits of the key
   are the tag mask of the next round and the high `g` bits are the output. The initial shared
   secret has a fixed length; the output grows by `g` bits per round. Both sides stop at the
   first rejection.
3. **Data.** A piece of the output of `d + v` bits protects one packet: a pad of `d` bits and a
   mask of `v` bits for the tag of the ciphertext. The hash key of the data tag is a separate part
   of the shared secret.
4. **Adversary.** In every round the adversary reads not all channels and chooses which, adaptively
   during the session. It may modify packets on any channel. It is unbounded in computation and
   memory.
5. **Proofs.** The main statements are machine-checked in Lean 4.36 without Mathlib.

## 1. Summary

**The building blocks are known.** Every building block was published long ago: XOR splitting of
a key into "n of n" shares (not later than 1983-1996); sending the parts over channels against an
adversary who sees not all channels (1984-2003); the Wegman-Carter tag with one hash key and fresh
masks (1981) and the analysis of the leak through an open "accepted/rejected" answer (2014); the
key-growing loop in which the mask of the next tag comes from the key just obtained (QKD,
1984-2020); a pad with a tag, and the transfer of guarantees from an ideal key to the obtained
one (2005-2014); the limits of a public channel (1949, 1993). None of these is new on its own.

**The combination was not found.** No paper, patent or product was found with all of the
following together: ordinary parallel channels; an adversary who in each round reads not all
channels, chosen by the adversary, but modifies any of them; a short shared secret of fixed
length; a tag on the delivered key itself with an open answer; the mask of the next tag taken from
the accepted key, with unbounded growth; explicit error bounds. Machine-checked proofs of such a
scheme, or of its active-adversary part, were not found either.

**Three closest analogues.** (1) Garay, Givens, Ostrovsky 2010/2014, Section 5: over `n` wires a
fixed initial secret gives unbounded communication with an explicit error bound, and the adversary
sees the acceptance bit. But the adversary corrupts only its own `t < n` wires, and unboundedness
is obtained by excluding wires, not by growing the key. (2) Key growth in QKD with a reused hash
key (Kiktenko et al. 2020, Walenta et al. 2014, analysis by Portmann 2014): the same loop as in
item 2, but on a quantum resource. (3) DSKE (Lo et al. 2022-2024, Quantum Bridge): classical
information-theoretically secure key establishment by splitting through intermediaries with
Carter-Wegman tags, but on large pre-distributed tables and without growth.

**Patents.** No document found claims the chain of items 1-3. Closest to item 1 by claim wording
are documents that are no longer in force: Siemens EP3439227A1 (application refused), Cisco
US20030149869A1 and EP1470660B1 (abandoned, expired), Liss US20020146119A1 (abandoned). They bear
on the novelty of plain splitting over channels. Among documents in force by label, the closest
are US10536269B2 and US10356054B2 (Secret Double Octopus) and US8050410B2 (UTI). Official
statuses were not checked (Section 7).

**Extensions** (an initial session with an open channel, a confirmation string, data during the
session and in both directions, a threshold over channels) are compared separately in Section 8.
None is new on its own; the combination with the base part was not found. Closest sources: GGO
2010/2014 Section 5, De Lazzari et al. 2026, Toshiba US12689500B2, Ito-Saito-Nishizeki 1987/1993.

## 2. Elements of the technology and the closest known results

| Element of the technology | Closest known result | Overlap and difference | Source |
|---|---|---|---|
| XOR splitting of a key into `m + 1` parts; any `m` parts say nothing about the key (item 1) | "n of n" splitting (unanimous consent, split knowledge): Karnin, Greene, Hellman 1983; Handbook of Applied Cryptography, Sec. 12.7.1, 1996: `m` random parts and a last part "secret minus their sum", with the remark that addition may be replaced by XOR; Schneier 1992 | The mechanism coincides completely. In the sources the parts are held by people or devices; there are no channels | [HAC, ch. 12](https://cacr.uwaterloo.ca/hac/about/chap12.pdf) [r]; [Schneier 1992](https://www.schneier.com/essays/archives/1992/04/sharing_secrets_amon.html) [r]; KGH: IEEE TIT 29(1), DOI 10.1109/TIT.1983.1056621 [a]; [NIST, split knowledge](https://csrc.nist.gov/glossary/term/split_knowledge) [r] |
| The parts go over different channels; the adversary sees not all of them (items 1, 4) | Passive SMT: Dolev, Dwork, Waarts, Yung (FOCS 1990; J. ACM 40(1), 1993): against a passive adversary `t + 1` disjoint paths are necessary and sufficient. Wire-Tap Channel II (Ozarow, Wyner 1984). Multipath key reinforcement `k' = k ⊕ v1 ⊕ … ⊕ vj` (Chan, Perrig, Song, IEEE S&P 2003; the authors attribute the idea to Anderson and Perrig). An IETF draft with XOR "k of k" over disjoint paths and a reference to Shannon (2019). Passive multipath transmission without a shared key, where the adversary sees up to `t_e` of `n` paths at once and switches every `λ` bits; transmission is possible even for `t_e = n − 1`, and in one scheme a key established without a shared secret then selects the secret paths (Ahmadi, Safavi-Naini 2014) | The passive part of the technology is the standard solution of passive SMT for `t ≤ n − 1`. Re-selection of channels by the adversary is present in Ahmadi and Safavi-Naini. There is no difference in the passive model; there is no active adversary and no tag there | SMT thresholds after [Franklin, Wright, J. Cryptology 2000](https://link.springer.com/content/pdf/10.1007/s001459910002.pdf) [r]; DDWY: DOI 10.1145/138027.138036 [a]; Ozarow-Wyner: DOI 10.1002/j.1538-7305.1984.tb00072.x [r]; [Chan-Perrig-Song, Sec. 6.1](https://www.ieee-security.org/TC/SP2020/tot-papers/chan-2003.pdf) [r]; [draft-rass-panrg-mpath-usecase-01](https://datatracker.ietf.org/doc/draft-rass-panrg-mpath-usecase/) [r; status: expired]; [arXiv 1401.3659](https://arxiv.org/abs/1401.3659), [full text](https://ar5iv.labs.arxiv.org/html/1401.3659) [r] |
| The adversary reads at most `m` channels but may modify any (item 4) | Reading and writing are different sets: the adversarial wiretap channel (Wang, Safavi-Naini, IEEE TIT 2016), where without a key `ρr + ρw < 1` is needed; ρ-AMD codes (Lin, Safavi-Naini, Wang 2016): the adversary reads a fraction `ρ` of the components and corrupts all components, but only by addition; keyless codes with leakage (Ahmadi, Safavi-Naini 2013); network coding with a shared secret (Jaggi et al., IEEE TIT 2008): the adversary sees everything and corrupts `z` edges, and a short secret gives a check hash; Sayyari, Langberg 2026: the adversary reads some nodes and corrupts others | The split "reads a part, corrupts everything" is published, but without a shared secret and without full replacement of a packet. When all parts may be replaced entirely, a keyless check is impossible, which is why the technology needs a shared secret. The corner of the model "reads ≤ `m` of `m + 1` in each round by its own choice, modifies any packet by a shift or a replacement, short shared secret, detection only" was not found separately | [arXiv 1312.6457](https://arxiv.org/abs/1312.6457) [r]; [arXiv 1607.00089](https://arxiv.org/abs/1607.00089) [r]; [ePrint 2013/637](https://eprint.iacr.org/2013/637) [r]; [arXiv 1708.05462](https://arxiv.org/abs/1708.05462) [r]; model of Jaggi et al. after [arXiv 0801.0701](https://arxiv.org/abs/0801.0701) [r]; [arXiv 2606.19305](https://arxiv.org/abs/2606.19305) [r] |
| Tag `hash k key ⊕ pad`: one hash key per session, a fresh mask per round, forgery probability at most about `1/2^w` (items 1-2) | Wegman, Carter 1981 (JCSS 22(3)); the notion of AXU is due to Krawczyk 1994 and the name to Rogaway 1995/1999; the same structure "secret hash plus key stream" is in IBM patent US5345507A (priority 1993) | The construction and the order of the bound coincide. Difference: in Wegman-Carter the tag protects a message; here it protects the delivered key itself (key confirmation) | Description of the scheme and references: [Portmann, arXiv 1202.1229](https://arxiv.org/abs/1202.1229) [r]; WC 1981: DOI 10.1016/0022-0000(81)90033-7 [a]; [US5345507A](https://patents.google.com/patent/US5345507A/en) [r] |
| The open answer "accepted/rejected" is visible to the adversary, hence secrecy with an error bound (item 1) | Portmann, "Key recycling in authentication" (IEEE TIT 60(7), 2014): the answer about a forgery reveals part of the hash key; `n` messages are protected with error `nε`, and an attack with success `n / 2^w` for a tag of `w` bits shows that the bound is tight. "Weak SMT-PD" (Garay, Givens, Ostrovsky): the adversary's view explicitly includes the bit "did the receiver accept" | The phenomenon and the form of the bound coincide. Difference: Portmann treats message authentication over one channel; GGO has no short shared secret in the ordinary mode | [arXiv 1202.1229](https://arxiv.org/abs/1202.1229) [r; abstract: leak through the acceptance answer]; `nε` and tightness of the attack after the [full text](https://ar5iv.arxiv.org/html/1202.1229) [r]; [GGO, Sec. 5](https://web.cs.ucla.edu/~rafail/PUBLIC/113.pdf) [r] |
| Key growth: the mask of the next tag comes from the accepted key, an output of `g` bits per round, a shared secret of fixed length, stop at the first rejection (item 2) | The QKD loop: Bennett, Brassard 1984 (spent authentication key bits are replaced by fresh ones from the quantum channel); "quantum secret growing" (Gisin et al. 2002); a composable chain of rounds (Ben-Or et al. 2005; Müller-Quade, Renner 2009); accounting of net gain (Fung, Ma, Chau 2010); a reusable hash key and masks from the previous output (Walenta et al. 2014; Kiktenko et al., IEEE TIT 2020: a "recycled key" once, the one-time-pad masks of the tag from each round, the process is stopped on failure) | The loop and the accounting coincide almost verbatim. Difference: the resource is quantum, and the tag protects the discussion over a public channel, not the delivered key. A classical multichannel growth loop was not found | BB84 citation via [Prisco 2023](https://arxiv.org/abs/2311.10636) [r]; [quant-ph/0101098](https://arxiv.org/abs/quant-ph/0101098) [r]; [quant-ph/0409078](https://arxiv.org/abs/quant-ph/0409078) [r; introduction: authentication key from a previous QKD round]; [arXiv 1006.2215](https://arxiv.org/abs/1006.2215) [r]; [arXiv 0910.0312](https://arxiv.org/abs/0910.0312) [r]; [arXiv 1309.2583](https://arxiv.org/abs/1309.2583) [r]; [arXiv 1903.10237](https://arxiv.org/abs/1903.10237) [r] |
| Multiwire transmission with an open authentic channel (items 1, 4) | SMT with public discussion: Garay, Ostrovsky 2008; Shi, Jiang, Safavi-Naini, Tuhin (ISIT 2009; IEEE TIT 57(1), 2011): with an open but unforgeable channel `n ≥ t + 1` suffices; the message is masked by the XOR of random pads of all received wires, corruption is detected by a hash from a Wegman-Carter family, and the open channel announces which wires were accepted | Item 1 coincides, including detection of corruption and the open announcement of the result. Difference: authenticity comes from a separate open authentic channel, not from a short shared secret; the adversary modifies only its own `t` wires; the key does not grow | [arXiv 0901.2192](https://arxiv.org/abs/0901.2192) [r]; protocol after the [full text](https://ar5iv.labs.arxiv.org/html/0901.2192) [r] |
| Unbounded work over several channels from an initial secret of fixed length (item 2) | Garay, Givens, Ostrovsky, "Secure Message Transmission with Small Public Discussion" (ePrint 2009/519; EUROCRYPT 2010; IEEE TIT 60(4), 2014), Theorem 5.1: an initial shared secret of `O(n²)` field elements permits communication over the wires indefinitely; the probability of ever accepting a false message is at most `tδ` | The outcome "fixed secret, unbounded communication" and the explicit error bound coincide. Difference: the adversary reads and modifies the same `t < n` wires, and the rest are untouched; unboundedness is obtained by excluding corrupted wires, and the key does not grow. In the model of the technology, where any channel may be modified, this technique does not work | [ePrint 2009/519](https://eprint.iacr.org/2009/519) [r]; [full text, Sec. 5](https://web.cs.ucla.edu/~rafail/PUBLIC/113.pdf) [r] |
| Incomplete observation over time instead of over channels | Dolev, Kopeetsky, Shamir (RFID; arXiv 0903.5177; Theory of Computing Systems 2011): the adversary misses at least one of `n` consecutive sessions; a shared vector of keys is updated by XOR with a random vector that the tag sends in each session; a lower bound on the consumption of randomness is proved | The idea "the adversary sees not everything, the shared secret is refreshed by transmitted randomness" coincides. Difference: sessions are skipped in time, the key does not grow, there are no multiple channels | [arXiv 0903.5177](https://arxiv.org/abs/0903.5177) [r]; journal version after [dblp](https://dblp.org/rec/journals/mst/DolevKS11.html) [u] |
| Other resources for information-theoretic expansion of a short key | Bounded memory (Maurer 1992; Aumann, Ding, Rabin 2002); limited access to a set of servers (Rabin 2005); intermediaries with pre-distributed tables (DSKE, 2022); randomness beacons (Ling, Wildfeuer, Scarani 2017: key growth is quantum-secure, but not information-theoretically) | In this series the technology occupies the place "incomplete observation of ordinary channels". Closest in spirit is Rabin 2005: the adversary cannot watch everything | [Maurer 1992](https://crypto.ethz.ch/publications/Maurer92b.html) [r]; [Rabin 2005](https://cris.huji.ac.il/en/publications/provably-unbreakable-hyper-encryption-in-the-limited-access-model/) [a]; [arXiv 1707.02766](https://arxiv.org/abs/1707.02766) [r] |
| Splitting over paths together with information-theoretic authentication of the delivered key | QKD networks with trusted nodes: Salvail et al. (J. Computer Security 2010): XOR of key parts over disjoint paths, checked by a MAC whose key comes from the delivered key itself; Beals, Sanders 2008; Beals, Hynes, Sanders 2009 (a short key split "n of n" over many paths, then used to authenticate the direct QKD channel); Robertson, Schaffner, Verschoor 2026 (AMD codes against modification of parts); earlier Rass, Sfaxi, Ghernaouti-Hélie 2006 (secret splitting over node-disjoint paths on top of QKD) | The architecture of item 1 coincides, including the check of the key. Difference: each hop is protected by QKD, the honest path cannot be modified, there is no end-to-end shared secret, and no key growth between the endpoints | [arXiv 0904.4072](https://arxiv.org/abs/0904.4072) [r]; [arXiv 0803.2919](https://arxiv.org/abs/0803.2919) [r]; [arXiv 0803.2717](https://arxiv.org/abs/0803.2717) [r]; [arXiv 2602.00069](https://arxiv.org/abs/2602.00069) [r]; [Rass et al., SECRYPT 2006](https://pdfs.semanticscholar.org/b914/aadc33250558562b64084e2e0924e31a3239.pdf) [r] |
| Classical information-theoretically secure key establishment through several independent intermediaries with Carter-Wegman tags | DSKE: Lo, Montagna, von Willich (arXiv 2205.00615, 2022); composable proof (Lin, von Willich, Lo, arXiv 2304.13789); IEEE LCN 2024 (arXiv 2407.20969); the Quantum Bridge product | The splitting coincides (XOR when `k = n`), as do tags with one-time parameters and the class of the claim ("a classical alternative to QKD"). Difference: the adversary reads all traffic, secrecy comes from large tables shared in advance with each intermediary; the tables are consumed and replenished physically; there is no growth | [arXiv 2205.00615](https://arxiv.org/abs/2205.00615) [r]; [arXiv 2304.13789](https://arxiv.org/abs/2304.13789) [r]; [arXiv 2407.20969](https://arxiv.org/abs/2407.20969) [r] |
| Explicit error bounds linear in the number of rounds | Ben-Or et al. 2005: `t` rounds give `t(ε_kd + ε_auth)`; Kiktenko 2020: `N_max(ε_auth + ε_QKD)`; Portmann 2014: `nε`; GGO: `tδ`. Lower bound on the key consumption for authenticating several messages: Rosenbaum 1993, Maurer 2000 | The form of the bounds coincides. The lower bound shows that `w` bits per round is the unavoidable order of consumption | see above; [Maurer 2000](https://crypto.ethz.ch/publications/Maurer00a.html) [r]; [Rosenbaum 1993](https://link.springer.com/article/10.1007/BF00198462) [r] |
| A pad of `d` bits and a tag mask of `v` bits, a separate data hash key (item 3) | A pad plus information-theoretic authentication on QKD keys is the usual scheme of the links of QKD networks (Salvail et al. 2010); Alomair, Poovendran 2009; a pad on an ε-secret key is ε-secret (Müller-Quade, Renner 2009) | Coincides. Item 3 as a method is not new | [arXiv 0904.4072](https://arxiv.org/abs/0904.4072) [r]; Alomair-Poovendran: J.UCS 15, 2009 [a]; [arXiv 1006.2215](https://arxiv.org/abs/1006.2215) [r] |
| Transfer of properties from an ideal key to the grown one (Lean: `key_use_bound`, `key_use_indist`) | Composable security of the key: Ben-Or et al. 2005; Portmann, Renner 2014: an ε-secret key suits any application with an additive ε | The idea coincides. Here it is proved in the counting style for this session | [quant-ph/0409078](https://arxiv.org/abs/quant-ph/0409078) [r]; [arXiv 1409.3525](https://arxiv.org/abs/1409.3525) [r] |
| Necessity of partial observation, and pairing (Lean: `growth_pairing`, `all_tapped_session_leaks`) | Shannon 1949; Maurer 1993 (upper bounds on the key under public discussion); Tyagi, Watanabe 2014-2015 (one-shot converse); Scarani et al. 2009: key growth is "unattainable by classical means alone" | Known as mathematics. A statement in which one and the same protocol grows a key when the channel is closed and falls under the public-channel bound when all channels are open was not found in the literature; this is a matter of presentation, not a new fact | [Maurer 1993](https://crypto.ethz.ch/publications/Maurer93a.html) [r]; [arXiv 1404.5715](https://arxiv.org/abs/1404.5715) [r]; [arXiv 0802.4155](https://arxiv.org/abs/0802.4155) [r] |
| Necessity of randomness in the split (Lean: `deterministic_split_leaks`) | Secret splitting is impossible without randomness: folklore; quantitatively, Blundo, De Santis, Vaccaro 1996 | Known | Inf. Comput. 131(2), DOI 10.1006/inco.1996.0095 [a] |
| Machine verification in Lean without Mathlib, an audit of axioms, an independent checker | See Section 5 | No formalizations were found for this scheme or for its active-adversary part | Section 5 |

### Four features in the closest analogues

Features: (a) the adversary reads not all channels but may modify any; (b) the open answer
"accepted/rejected" is visible to the adversary and accounted for in the bound; (c) the key grows
from a short shared secret of fixed length; (d) the error bounds are explicit.

| Analogue | (a) | (b) | (c) | (d) |
|---|---|---|---|---|
| Garay, Givens, Ostrovsky 2010/2014, Sec. 5 | No: reads and modifies the same `t < n` wires | Yes: the acceptance bit is added to the adversary's view | No growth; a fixed secret suffices for unbounded communication by excluding wires | Yes: `tδ` |
| Shi et al. 2011 (SMT with public discussion) | No: only its own `t` wires | Yes: the open channel announces which wires were accepted | No: there is no shared secret, there is an open authentic channel | Yes: (ε, δ) |
| Salvail et al. 2010 (QKD networks) | No: the honest path cannot be modified | Partly: the receiver answers over the paths | No | Yes |
| Kiktenko et al. 2020; Walenta et al. 2014 (QKD) | Not applicable: the adversary reads and modifies the whole classical channel, and the resource is the quantum channel | Yes: on failure the process stops, the outcome is visible | Yes | Yes: linear in the number of rounds |
| Portmann 2014 | Not applicable: one channel | Yes | The hash key is reused, the masks come from outside | Yes: `nε`, the bound is tight |
| DSKE 2022-2024 | No: the adversary reads all traffic, secrecy comes from the tables held with intermediaries | [u] | No: the tables are consumed | Yes: composable ε |
| ρ-AMD (Lin, Safavi-Naini, Wang 2016) | Yes, but only by addition and without a shared secret | Not applicable | No | Yes |
| Dolev, Kopeetsky, Shamir 2011 | In time: the adversary misses at least one of `n` sessions | In patent US8332645B2: the answer "positive/negative" | No: the keys are updated but do not grow | [u] |
| The technology of this work | Yes | Yes | Yes | Yes |

## 3. Patents and applications

Method. Google Patents was searched by full text and claims (US, EP, WO, CN, RU and other
offices; Chinese documents in Google's machine translation), and the official EPO publication
server was used for the texts of EP documents and PDF copies of US patents.

How to read the columns. "Status" is the label of Google Patents or the legal events it shows
(USPTO and INPADOC data). Google Patents itself warns that status is an assumption and not a
legal conclusion. Official registers (Russian, EPO, USPTO) could not be read (Section 7), so every
status needs verification. "Overlap" is an assessment from the independent claims unless stated
otherwise; it is not a legal interpretation.

Result of the section: no open document claims the chain of items 1-3. Closest to item 1 by
claim wording are documents that are no longer in force (A1-A3). Documents in force add features
that the technology does not have: routing through nodes, intermediaries, QKD devices, pads
written in advance.

### A. Splitting a key or data over several channels or routes (without QKD)

| No. | Document | Applicant (holder) | Priority | Status | Status source | Overlap with items 1-3 |
|---|---|---|---|---|---|---|
| A1 | [EP3439227A1](https://patents.google.com/patent/EP3439227A1/en) "Secure communications on multiple channels without key exchange" | Siemens AG; Siemens Corp | 2017-08-01 | Application refused (since 2020-04-06), no patent | Google Patents, EPO events (INPADOC) [r]; text from the [EPO publication server](https://data.epo.org/publication-server/rest/v1.0/publication-dates/20190206/patents/EP3439227NWA1/document.html) [r] | Almost all of item 1, but for plaintext: `n` channels, `n − 1` random numbers of the same length, the receiver adds all messages by XOR. No tag, answer or growth. The main earlier document for item 1 |
| A2 | [US20030149869A1](https://patents.google.com/patent/US20030149869A1/en); EP1470660B1; EP1732259B1 | Cisco Technology | 2002-02-01 | US abandoned; both EP expired (final date 2023-01-29) | Google Patents labels [r] | Item 1 for `m = 1` and part of item 3: a random key stream over one physically separate path, the data under that stream over another. The granted EP claims ([EP1470660B1](https://data.epo.org/publication-server/rest/v1.0/publication-dates/20060823/patents/EP1470660NWB1/document.html), [EP1732259B1](https://data.epo.org/publication-server/rest/v1.0/publication-dates/20080625/patents/EP1732259NWB1/document.html) [r]) add path separation by MPLS or strict IP routing and caching of the key stream. No authentication |
| A3 | [US20020146119A1](https://patents.google.com/patent/US20020146119A1/en) | A. Liss | 2001-02-05 | Abandoned (2005) | Google Patents [r] | Item 1 for `m = 1`: a pad over one channel (under a DES cipher), the message under the pad over another |
| A4 | [US4802220A](https://patents.google.com/patent/US4802220A/en) | AT&T Bell Laboratories | 1985-03-20 | Expired (2006) | Google Patents [r] | Parts of a message over different ISDN channels. This is distribution of parts, not secret splitting |
| A5 | [US10356054B2](https://patents.google.com/patent/US10356054B2/en); continuation US11595359B2 | Secret Double Octopus | 2014-05-20 | In force by label, estimated expiry 2035-12-07; fourth-year fee paid 2023-01-06 | Google Patents, USPTO events [r]; for US11595359B2 [u] | Item 1 partly: (n,k) splitting of data over independent paths with forced routing through deployed intermediate nodes or a central controller, so that no router sees `k` shares; plus identification through split one-time values. The technology has no routing or nodes |
| A6 | [US10536269B2](https://patents.google.com/patent/US10536269B2/en) | Secret Double Octopus | 2015-02-25 | In force by label, expiry 2036-07-29 | Google Patents [r] | Items 2-3 partly: a shared random pad is accumulated from random bits sent during operation; the data are added to it before splitting over paths; the accumulated randomness is consumed in later windows. No hash, tag or answer |
| A7 | [US8050410B2](https://patents.google.com/patent/US8050410B2/en) | UTI Limited Partnership (Sanders, Beals) | 2006-12-08 | In force by label, expiry 2029-09-10 | Google Patents [r]; twelfth-year fee paid 2023-05-01 | The description discloses XOR "n of n" and that the key is learned only if all paths are compromised. The claim requires intermediaries that receive shares through systems with forward secrecy (the example is QKD) and re-randomize them |
| A8 | [US20080144836A1](https://patents.google.com/patent/US20080144836A1/en); WO2008143652A1; EP2098007 | UTI Limited Partnership | 2006-12-13 | Abandoned (2011); WO terminated; EP withdrawn | Google Patents [r] | Claim 1: choose routes, create key shares and send one share per route |
| A9 | [EP3291480B1](https://data.epo.org/publication-server/rest/v1.0/publication-dates/20200902/patents/EP3291480NWB1/document.html); [US11218292B2](https://patents.google.com/patent/US11218292B2/en) | multitiv GmbH | 2016-09-05 | EP granted 2020-09-02, current status not checked; US in force by label, expiry 2038-08-24 | EP: official EPO text [r], register not opened; US: Google Patents [r] | Item 1 for `m = 1`: a packet is split into two parts (a random key and the data under it), both are encrypted with a pad from a quantum generator recorded in advance at both sides and travel over two different paths. The technology has no pad recorded in advance |
| A10 | [US9832103B2](https://patents.google.com/patent/US9832103B2/en) | ETRI | 2014-11-24 | Expired for non-payment (2022) | Google Patents [r] | Threshold shares over paths; forgery is detected by comparing reconstructions from surplus shares |
| A11 | [US7693063B2](https://patents.google.com/patent/US7693063B2/en) | Fujitsu | 2005-06-14 | Expired for non-payment | Google Patents [r] | Threshold coding of blocks over routes |
| A12 | [US10887091B2](https://patents.google.com/patent/US10887091B2/en) | BAE Systems | 2018-11-27 | In force by label, expiry 2039-08-07 | Google Patents [r] | Splitting a message with repeated splitting of shares in nodes |
| A13 | [US6182214B1](https://patents.google.com/patent/US6182214B1/en) | Bay Networks; now RPX Clearinghouse | 1999-01-08 | Expired (2019) | Google Patents [r] | Threshold secret splitting over several messages of an unreliable network |
| A14 | [US8745372B2](https://patents.google.com/patent/US8745372B2/en) | Security First (Security First Innovations) | 2009-11-25 | In force by label, expiry 2031-07-14 | Google Patents [r] | Packet shares over different tunnels under tunnel keys, a computational model; the claim was not read |
| A15 | [US9130742B2](https://patents.google.com/patent/US9130742B2/en); in the family US9369275, US9544136 | California Institute of Technology; Purdue Research Foundation | 2012-03-30 | In force by label, expiry 2034-01-02 | Google Patents [r] | Key agreement in a wireless network with an active adversary: the key is encoded and sent through intermediate nodes over two-hop paths. The claim was not read |
| A16 | [CN114079562B](https://patents.google.com/patent/CN114079562B/en) | Beijing Jinghang Research Institute of Computing and Communication | 2021-11-18 | In force by label | Google Patents [r] | Threshold parts of data over paths chosen by an SDN controller |

### B. QKD networks with several routes

| No. | Document | Applicant (holder) | Priority | Status | Status source | Overlap with items 1-3 |
|---|---|---|---|---|---|---|
| B1 | [US7236597B2](https://patents.google.com/patent/US7236597B2/en) | BBN Technologies | 2002-12-20 | Expired (2024) | Google Patents [r] | Key relay in a QKD network; the dependent claims have splitting over several disjoint paths |
| B2 | [US10348493B2](https://patents.google.com/patent/US10348493B2/en); family WO2016112086A1, EP3243295B1 | Alibaba Group | 2015-01-08 | US in force by label, expiry 2036-08-03; EP3243295B1 granted 2020-04-22, status not checked | Google Patents [r]; grant date of the EP: open EPO data [r] | A QKD device agrees keys over two or more paths through relays; claim 18 combines the path keys. In the granted [EP3243295B1](https://data.epo.org/publication-server/rest/v1.0/publication-dates/20200422/patents/EP3243295NWB1/document.html) claim 1 [r]: risk assessment of each path from errors and losses, and combination of the keys if at least one path is in order |
| B3 | [EP4128646B1](https://patents.google.com/patent/EP4128646B1/en) | Deutsche Telekom | 2020-04-02 | In force by label; terminated in several countries, annual fees for 2025-2026 shown as paid in GB, DE, FR, ES, IT, AT | Google Patents, events [r]; text from the EPO publication server [r] | Claim 1 [r]: two nodes of a QKD network send a terminal XOR combinations of shared random numbers over at least 2 disjoint VPN paths; the terminal extracts a reference key and uses it for symmetric encryption |
| B4 | [CN116418490B](https://patents.google.com/patent/CN116418490B/en) | Shandong Institute of Quantum Science and Technology; QuantumCTek | 2021-12-30 | In force by label | Google Patents [r] | Paths without common relays; the path keys are mixed through an FFT and an HMAC on a key agreed in advance. The same applicant has the application [CN114679256A](https://patents.google.com/patent/CN114679256A/en): a relay mixes by network coding the key packets that arrived over `N` paths (by label under examination [r]) |
| B5 | [US12120224B2](https://patents.google.com/patent/US12120224B2/en) | Adva Network Security | 2021-07-19 | In force by label, expiry 2043-04-13 | Google Patents [r] | Masking of relayed keys, trust only in the ends of the chain |
| B6 | [RU2812343C1](https://patents.google.com/patent/RU2812343C1/ru) | SMARTS-Quanttelecom LLC | 2023-06-16 (filing) | Published 2024-01-30; no status field on the page | Google Patents [r]; the Russian patent office was not accessible | A QKD network: a random string per route, the final key is the XOR of the strings of all routes; the number of hash bits for node authentication varies with the computed probability of an attack |
| B7 | [RU2820558C1](https://patents.google.com/patent/RU2820558C1/ru) | SMARTS-Quanttelecom LLC | 2023-07-05 (filing) | Published 2024-06-05; no status field on the page | Google Patents [r]; the Russian patent office was not accessible | XOR of route strings; the number of connections is chosen for the required probability of an attack |

### C. Universal-hash authentication and refresh of the authentication key

| No. | Document | Applicant (holder) | Priority | Status | Status source | Overlap with items 1-3 |
|---|---|---|---|---|---|---|
| C1 | [US4588985A](https://patents.google.com/patent/US4588985A/en) | IBM (Carter, Wegman) | 1983-12-30 | Expired | Google Patents [r] | A tag on a polynomial hash (claim 19) |
| C2 | [US5345507A](https://patents.google.com/patent/US5345507A/en) | IBM (Herzberg, Krawczyk, Kutten, Mansour) | 1993-09-08 | Expired (2013) | Google Patents [r] | The tag structure of item 1: a secret hash (remainder of division by a secret polynomial) plus a key stream |
| C3 | [US8762728B2](https://patents.google.com/patent/US8762728B2/en) | QinetiQ; now IonQ | 2008-12-05 | In force by label, expiry 2030-01-21 | Google Patents [r] | Dependent claim 4: a part of the quantum key generates or refreshes the authentication key (the analogue of item 2 inside QKD) |
| C4 | [US11930101B2](https://patents.google.com/patent/US11930101B2/en) | evolutionQ | 2020-05-06 | In force by label, expiry 2042-04-22 | Google Patents [r] | Dependent claim 21: a part of the output key replenishes the authentication keys; the independent claims have a computational pre-check |
| C5 | [US10313114B2](https://patents.google.com/patent/US10313114B2/en) | Alibaba; now Cloud Intelligence (Singapore) | 2015-07-31 | In force by label, expiry 2037-07-07 | Google Patents [r] | The description: a part of the quantum key of each agreement is the authentication key of the next. The claim was not read. An application of the same company, WO2017031228A1, describes this as earlier practice |
| C6 | [US8483394B2](https://patents.google.com/patent/US8483394B2/en); [US9509506B2](https://patents.google.com/patent/US9509506B2/en) | Los Alamos National Security (now Triad) | 2010-06-15; 2011-09-30 | The first expired for non-payment; the second in force by label until 2035-02-17 | Google Patents [r] | The descriptions: a Wegman-Carter variant, the initial authentication key is replaced by QKD bits. The claims were not read |
| C7 | [RU2736870C1](https://patents.google.com/patent/RU2736870C1/ru) | InfoTeCS JSC | 2019-12-27 | "active" in the family table | Google Patents [r]; the Russian patent office was not accessible | The authentication and encryption keys of QKD service messages are refreshed from the accumulated quantum key; a message authentication code under a GOST standard, computational |

### D. Information-theoretic systems with intermediaries, pads, other

| No. | Document | Applicant (holder) | Priority | Status | Status source | Overlap with items 1-3 |
|---|---|---|---|---|---|---|
| D1 | [US12143481B2](https://patents.google.com/patent/US12143481B2/en); parent [US11177950B2](https://patents.google.com/patent/US11177950B2/en) | University of Toronto (Lo, Montagna) | 2019-09-30 | In force by label, expiry 2041-10-19 (parent: 2040-09-30) | Google Patents [r] | A key is assembled from values shared in advance with several third-party providers; XOR and Wegman-Carter are in dependent claims 5 and 15. The basis of DSKE. The technology has no providers with tables |
| D2 | [US12301702B2](https://patents.google.com/patent/US12301702B2/en) | Quantum Bridge Technologies | 2022-11-15 | In force by label, expiry 2043-10-20 | Google Patents [r] | A distributor hands indexed random data to a server and a client; the description has threshold splitting, a universal hash, a pad, information-theoretic security |
| D3 | [US8842839B2](https://patents.google.com/patent/US8842839B2/en); [US9191198B2](https://patents.google.com/patent/US9191198B2/en) | Hewlett-Packard (now HPE) | 2005-09-29; 2005-06-16 | The first in force by label until 2033-02-01; the second expired for non-payment | Google Patents [r] | Management of one-time pads; Wegman-Carter and pad replenishment appear only in the description |
| D4 | [US8332645B2](https://patents.google.com/patent/US8332645B2/en) | Yeda Research and Development; Sami Shamoon College of Engineering; S. Dolev | 2006-09-11 (provisional application) | Granted 2012-12-11, term extended by 922 days; current status not checked | Patent text (PDF) [r]; status [u] | An RFID tag and a reader: an array of keys is refreshed with a new random vector from the tag's message; the reader answers "positive/negative"; "watermarks" in the message. A temporal analogue of partial observation and of item 2; it does not concern an implementation over channels |

Other Russian documents seen and less close: [RU2752844C1](https://patents.google.com/patent/RU2752844C1/ru) and [RU2764458C1](https://patents.google.com/patent/RU2764458C1/ru) (InfoTeCS JSC; a QKD key added to a key from keys distributed in advance, and double protection of a key on one route), [RU2480923C1](https://patents.google.com/patent/RU2480923C1/ru) (a military communications academy; a key over channels with errors, the hash is a random binary matrix; by Google Patents events the patent has been void for non-payment since 2014). A Russian patent on splitting a key over ordinary, non-quantum, parallel channels was not found.

Checked and not relevant to items 1-3: EP3709563B1 (Universidade de Vigo, priority 2017-11-08; a key from several pairs of unreliable QKD generators with post-processing; EPO text [r]), US12058246B2 (NICT; keys on directional carriers), US6128774A (Necula, Lee; a safety proof of code shipped with the code, expired). No patents were found whose claimed subject is machine-checked proofs of the security of a cryptographic protocol.

### Closest documents in force by label

By claim wording closest to items 1-3:

1. **US10536269B2** (Secret Double Octopus, to 2036): accumulation of a shared pad from transmitted
   randomness and splitting of data under it over paths. Closest to the combination of items 2-3
   with multichannel transmission; the claim has no tag and no answer.
2. **US10356054B2 and the continuation US11595359B2** (Secret Double Octopus, to 2035): splitting
   of data over independent paths with controlled routing. It would matter if an implementation
   forced packets through chosen nodes.
3. **US8050410B2** (UTI, to 2029): "n of n" splitting is disclosed in the description; the claim
   requires intermediaries with re-randomization. It would matter in a deployment through relays.

For novelty, documents no longer in force matter more: EP3439227A1 (Siemens), US20030149869A1 and
EP1470660B1 (Cisco), US20020146119A1 (Liss), together with the descriptions A7 and D1 and the
literature of Section 2.

## 4. Products and standards

No product or standard was found that combines splitting of a key over ordinary parallel
channels, a Wegman-Carter tag on a short shared secret, and key growth. No vendor was found that
hands the buyer machine-checked proofs of the security of key agreement.

| Product or document | Who, when | What it does | Overlap with the technology | Source |
|---|---|---|---|---|
| DSKE, the Quantum Bridge platform | Quantum Bridge Technologies (Canada); paper 2022, IETF draft 2024-2025 | A key through several intermediaries ("Security Hubs"), secret splitting, a pad on every hop, Carter-Wegman tags; information-theoretic security proved on paper in a composable model | The closest commercial analogue. Secrecy comes from tables shared in advance with each intermediary; there is no key growth; there is no machine verification | [qubridge.io](https://qubridge.io/) [r]; [draft-mwag-dske-02](https://datatracker.ietf.org/doc/draft-mwag-dske/) [r; status: expired, updated 2025-09-18] |
| Phio TX | Quantum Xchange (USA), since 2019 | Key delivery separate from the data, over selected nodes | A separate path for the key; the keys come from PQC or QKD, security is computational; key splitting was not found | [quantumxc.com/phio-tx](https://quantumxc.com/phio-tx/) [r] |
| Qrypt | Qrypt (USA), since 2022 | Keys from random data downloaded from several cloud servers | The assumption "the adversary does not intercept everything" resembles partial observation; no information-theoretic claim was found | [qrypt.com](https://www.qrypt.com/) [r] |
| SKA-Platform | Arqit (United Kingdom) | Symmetric key agreement through data centers | Computational security | [article in techUK](https://www.techuk.org/resource/quantum-safe-symmetric-key-agreement-solutions.html) [r; the vendor site did not open] |
| Clarion KX | ID Quantique (Switzerland), 2024 | Distribution of QKD and PQC keys | Out-of-band key delivery; QKD and PQC | [announcement](https://www.idquantique.com/id-quantique-launches-clarion-kx/) [r] |
| Integration with Nokia | Quantropi and Nokia, June 2026 | Out-of-band key delivery: the vendor's D-QKD technology together with a Nokia management server | Security against classical and quantum adversaries is claimed; information-theoretic security and splitting over channels are not claimed | [The Quantum Insider, 2026-06-10](https://thequantuminsider.com/2026/06/10/quantropi-and-nokia-launch-integrated-quantum-safe-key-distribution-solution/) [r] |
| Secret Double Octopus | Israel, 2015 | Originally data transmission by secret splitting over several routes | The company now sells passwordless authentication; no multipath product is offered | [doubleoctopus.com](https://doubleoctopus.com/) [r] |
| ITU-T Y.3800-Y.3804, Y.3815; X.1710, X.1711, X.1712 | ITU-T, 2019-2026 | QKD networks: trusted nodes, key relay, key management | The relay is sequential and the node knows the key; parallel "n of n" splitting is not in the available parts. X.1711 names Wegman-Carter with a shared key as an example of authentication | ITU-T catalogs [r]; full texts not read |
| ITU-T X.1714 "Key combination and confidential key supply for QKDN" | ITU-T, 10/2020, in force | Combination of keys from different sources inside a QKD network, including XOR of several inputs (by an excerpt) | XOR of several keys; this is not splitting a key over parallel channels | [catalog](https://www.itu.int/rec/T-REC-X.1714) [r]; XOR by an excerpt from the PDF [u] |
| ETSI GS QKD 014, GS QKD 020; ISO/IEC 23837-1, -2 | ETSI ISG QKD; ISO/IEC JTC 1/SC 27 | Key delivery interfaces; key exchange between management systems; requirements for QKD modules | The ETSI 014 interface is suitable for delivering a key from any source, including this technology | ETSI and ISO pages [r] |
| draft-li-ipsecme-qkd-multipath-secret-sharing-01 | IETF, individual draft, 2026 | Threshold secret splitting over independent paths in QKD key relay (SRv6) | Splitting over paths inside a QKD network; no authentication on a short secret and no growth | [datatracker](https://datatracker.ietf.org/doc/draft-li-ipsecme-qkd-multipath-secret-sharing/) [r; status: expired, updated 2026-08-31] |
| draft-rass-panrg-mpath-usecase-01 | IETF, individual draft, 2019 | XOR "k of k" over disjoint Internet paths, a reference to perfect secrecy; authentication is computational, through neighbors | Item 1 coincides in the passive model | [datatracker](https://datatracker.ietf.org/doc/draft-rass-panrg-mpath-usecase/) [r; status: expired] |
| RFC 8784 (IKEv2 with a pre-shared key); ETSI TS 103 744 | IETF, ETSI | Mixing a pre-shared key into a computational key exchange | What buyers will compare with; no information-theoretic security | [RFC 8784](https://www.rfc-editor.org/rfc/rfc8784.html), [ETSI TS 103 744](https://etsi.org/deliver/etsi_ts/103700_103799/103744/01.02.02_60/ts_103744v010202p.pdf) [r] |
| Key components and split knowledge: ANSI X9.24-1, ISO 11568, NIST SP 800-57 | banking and NIST standards | A key is divided into components, each saying nothing about the key; the components travel over different channels or to different custodians | A procedural analogue of item 1 without an adversary model, authentication or growth | [NIST glossary](https://csrc.nist.gov/glossary/term/split_knowledge) [r]; ANSI and ISO [r] |
| R 1323565.1.060-2024, R 1323565.1.061-2024, R 1323565.1.046-2023 (TC 26); PNST 829-2023, 830-2023 | Russia | Key systems on QKD with trusted intermediate nodes | A Russian document on splitting a key over several channels was not found | [r] |

## 5. Existing formalizations

No machine-checked proofs were found for this scheme. They were not found for its
active-adversary part either: a Wegman-Carter tag with a reused hash key and an open acceptance
bit, key growth, multichannel splitting against an active adversary, and the impossibility of key
growth over a public channel. Closest are two proofs of BB84 of October 2026, but in both an
authenticated classical channel is taken as an assumption, and the consumption and replenishment
of the authentication key are not modeled.

| Development | System | What is proved | Relation to the technology | Source |
|---|---|---|---|---|
| FVQKD (Deng, Ji, Zhang, Zhou, 2026-10-22) | Rocq, MathComp, CoqQ | Composable security of finite-key BB84, without `admit`; conditions not named in the paper proof were found | Closest in level: information-theoretic key agreement verified end to end. The channel is quantum, authentication is an assumption, there is no key growth | [arXiv 2610.30645](https://arxiv.org/abs/2610.30645) [r] |
| "Quantum Cryptography and Autoformalization in Lean" (Ben Shahar, Morag, Englund, Sulimany, 2026-10-12) | Lean 4 and Mathlib | Composable security of BB84 against coherent attacks with a finite block; only the standard Lean axioms | The same language and the same set of axioms as this work. The channel is quantum, authentication is an assumption | [arXiv 2610.17286](https://arxiv.org/abs/2610.17286) [r] |
| lean4crypto, VCVio | Lean 4 and Mathlib | Perfect secrecy of the one-time pad | Coincides with `OTP.perfect_secrecy`; a small part of this work | [lean4crypto](https://formalverification.github.io/lean4crypto/OTP/PerfectSecrecy.html) [r]; [VCVio, Examples/OneTimePad](https://github.com/Verified-zkEVM/VCVio/tree/main/Examples/OneTimePad) [r] |
| formal-universal-hashing (Baliuka, work in progress) | Lean 4 and Mathlib | Definitions of universal families, including XOR-universal and AXU; multiplication by a random binary matrix and by a Toeplitz matrix are proved to be universal families | The level of hash families; authentication itself, forgery and key reuse are absent. The author warns that the development is not for use in security | [GitHub](https://github.com/adomasbaliuka/formal-universal-hashing) [r] |
| Universal_Hash_Families (Karayel, 2022) | Isabelle/HOL, AFP | `k`-universal families, the Carter-Wegman construction on polynomials | Hash families only, no MAC | [AFP](https://isa-afp.org/entries/Universal_Hash_Families.html) [r] |
| SSProve | Rocq | XOR "2 of 2" secret splitting with zero advantage, Shamir's scheme | Secret splitting without channels and without an active adversary | [SSProve](https://github.com/SSProve/ssprove) [r] |
| EasyCrypt: secret splitting in MPC; ChaCha20-Poly1305 | EasyCrypt | Secret splitting inside MPC protocols (Eldefrawy, Pereira, ePrint 2019/922); computational security of an AEAD with the structure "polynomial plus mask" | A computational model; the hash key is fresh for every nonce, there is no open bit with a reused key | [ePrint 2019/922](https://eprint.iacr.org/2019/922) [r]; [chacha_poly.ec](https://raw.githubusercontent.com/EasyCrypt/easycrypt/main/examples/ChaChaPoly/chacha_poly.ec) [r] |
| HOPSCOTCH (Dziembowski et al., 2026-08-06) | Lean 4, Mathlib, VCVio | Computational proofs by game hops, including encrypt-then-MAC | A computational analogue of item 3 | [arXiv 2608.06261](https://arxiv.org/abs/2608.06261) [r] |
| Independent re-check by a kernel and a list of allowed axioms | Lean (lean4checker, third-party kernels), Rocq, Metamath | Documented practice | The method used here (a re-check by the nanoda checker) is not new in itself | [Lean reference: Validating Proofs](https://lean-lang.org/doc/reference/4.36.0/ValidatingProofs/) [r] |

What was found in no system: SMT or PSMT; an information-theoretic Wegman-Carter tag with a reused
hash key and an open answer; a key-growth loop; public-channel bounds in the spirit of Maurer
1993; Shannon's inequality "the key is not shorter than the message" (only the sufficiency
direction was found, in lean4crypto). Lean developments in cryptography without Mathlib were not
found; this is an engineering choice of this work, not a new method.

## 6. What appears new, and on what basis

### 6.1. Known and published earlier

Every building block of items 1-5 is published (Section 2): "n of n" splitting and its
transmission over channels against an adversary who sees not all channels (1983-2003), the
Wegman-Carter tag (1981) and the analysis of the leak through an open answer (2014), the
key-growth loop with the mask of the next tag from the obtained key (QKD, 1984-2020), a pad with a
tag (the practice of QKD networks), the transfer of guarantees from an ideal key (2005-2014), the
public-channel bounds (1949, 1993). Patents on splitting a key or data over several routes have
existed since 1985 (Section 3).

### 6.2. What appears new

| No. | What | Basis | 
|---|---|---|
| N1 | The protocol as a whole: items 1-3 over ordinary (non-quantum) parallel channels, where the tag protects the delivered key itself, the mask of the next tag is taken from the accepted key, and the initial shared secret is fixed | Not found in papers (Section 2), patents (Section 3) or products (Section 4). Closest: GGO 2010 (multiwire communication from a fixed secret, but by excluding wires), QKD with a reused hash key (the same loop on a quantum resource), DSKE (classical, but tables with intermediaries). A patent examination might regard N1 as an obvious combination of the QKD key-growth loop and multipath splitting |
| N2 | The adversary model: in each round it reads at most `m` of `m + 1` channels by its own choice, modifies any packet by a shift or a replacement, short shared secret, detection only, explicit error bounds | Neighboring corners are published without a key (adversarial wiretap, ρ-AMD, SMT) or with a static adversary on `t` wires (GGO). This corner was not found separately |
| N3 | Machine-checked proofs: a Wegman-Carter tag with a reused hash key and an open answer, key growth, transfer to data, necessity of partial observation and of randomness, pairing, accounting of consumption | Section 5: the closest formalizations (BB84 in Rocq and Lean) take authentication as an assumption |
| N4 | Pairing: one protocol grows a key when the channel is closed and falls under the public-channel bound when all channels are open | A separate statement of this kind was not found; both facts are known separately. This is mathematics and presentation |

"Not found" is weak evidence of absence. The search was limited (Section 7). Whether any of N1-N4
is novel or patentable is not established here.

## 7. Limits of this survey

**Official patent statuses.** No status was compared with an official register. Statuses are
taken from Google Patents (labels and USPTO and INPADOC legal events). They need verification,
especially for the documents in force by label: A5-A7, A9, A12, A14-A16, B2-B5, C3-C6, D1-D3.
Official registers of the Russian patent office, EPO and USPTO were not accessible, so the status
of the Russian patents (B6, B7, C7) is not officially verified, and Google Patents shows no
status for B6 and B7. The EPO publication server gave the official texts of the EP documents;
open EPO data contain only bibliographic data.

**Claims not read.** The claims of US9130742B2, US11595359B2, US8745372B2, US10313114B2,
US8483394B2 and US9509506B2 were not read. RU2817659C2, RU2840355C1, RU2845083C1, CN111448779B
(Huawei), US12453828B2 and WO2020125967A1 were seen but not opened.

**Databases not searched:** CNIPA, J-PlatPat, KIPRIS, the Eurasian patent office, WIPO Patentscope
directly, and paid databases (Derwent, Orbit, PatSnap). Chinese documents were examined only in
Google's machine translation; Japanese and Korean ones only if they appeared in results. The
classification search over H04L 9/085 together with H04L 9/3242, H04L 9/0891, H04L 63/18 and
H04L 45/24 is not exhaustive. The scientific search covered arXiv, IACR ePrint, the IETF
datatracker and general web search.

**Science.** The primary sources were not read in full: Dolev et al. 1993 (the thresholds are
taken from Franklin, Wright 2000 and other secondary sources), Wegman, Carter 1981, Karnin,
Greene, Hellman 1983, Maurer 1993, Rosenbaum 1993, Rabin 2005 (abstract only), Alomair,
Poovendran 2009 (abstract only). The full texts of the ITU-T and ETSI standards were not read,
only abstracts and tables of contents. Information on products comes from vendor sites and the
press; technical documentation was not read.

No query returned a document with the full combination. This is weak evidence of absence, not a
proof.

## 8. Extensions of the base protocol

Sections 1-7 compare the base part (items 1-5 at the beginning of this document). This section
compares what is added on top of it. Source markers are as above.

The extensions compared:

- **E1.** The initial shared secret is obtained in one session with an authentic open channel:
  the hash key is published after the packets are delivered, and Bob answers openly with a
  check string.
- **E2.** A confirmation string: Alice splits a fresh string of `c` bits over the same channels,
  and Bob returns it openly only if he accepted the round.
- **E3.** The key is used for data while the session is still running; the adversary chooses
  the next attacks after seeing the data packets.
- **E4.** Data in both directions on addressable pieces: the piece number is in the packet, the
  direction is fixed by the number, and a piece is checked once and destroyed whatever the
  outcome.
- **E5.** A threshold over channels without a finite field: one part for every `j`-subset of
  channels.
- **E6.** Machine-checked proofs for E1-E5.

### 8.1. Summary

None of E1-E5 is new on its own. The combination with the base part was not found:

- the initial session is run once, and afterwards the key grows without bound in the model "reads
  not all channels, but any may be modified";
- the confirmation string is split over the same channels, and the bound `1/2^c` applies to the
  whole session;
- machine-checked proofs for E1-E4.

| Extension | Assessment | Closest source | Confidence |
|---|---|---|---|
| E1 | Known in parts; the combination was not found | GGO 2010/2014, Sec. 5; Shi et al. 2011 | medium |
| E2 | Known in parts; the combination was not found. The feature most exposed to an obviousness argument | De Lazzari et al. 2026 | medium |
| E3 | Known in general form as a consequence of composable definitions | Ben-Or et al. 2005; Portmann 2014 | medium |
| E4 | Known in parts; the combination was not found; the inventive step is weak | Toshiba US12689500B2; ETSI GS QKD 014 | medium |
| E5 | Known | Ito, Saito, Nishizeki 1987/1993 | high for the mechanism |
| E6 | Not found | closest: OTP and MAC in CryptHOL | medium |

### 8.2. By extension

**E1. An initial secret through an authentic open channel.**

- Garay, Givens, Ostrovsky, "Secure Message Transmission with Small Public Discussion", EUROCRYPT
  2010 / IEEE TIT 2014, [PDF](https://web.cs.ucla.edu/~rafail/PUBLIC/113.pdf) [r: Sections 1, 3,
  5]. Section 5 proposes to establish, in the first execution of the protocol with public
  discussion, a shared key for encryption and authentication on the wires; the open channel is
  used twice in total and communication continues without bound (Theorem 5.1). It also says that
  direct use of such a key is limited, and unbounded operation is built on a "normal mode" and a
  "recovery mode", not on key growth. The check data are published after the transmission over
  the wires.
- Shi, Jiang, Safavi-Naini, Tuhin, "On optimal secure message transmission by public discussion",
  IEEE TIT 2011, [ar5iv 0901.2192](https://ar5iv.labs.arxiv.org/html/0901.2192) [r]. Over each
  wire go `(r_i, R_i)`; the receiver chooses a hash key after delivery and publishes
  `(h_i, r_i ⊕ h_i(R_i))`; the sender checks and publishes which wires agree. The hash is an
  almost strongly universal family; linearity is not stated.
- Franklin, Wright 1998/2000; Garay, Ostrovsky 2008 [u].

Coincides: an open authentic channel for detecting corruption; a hash key after delivery; a check
value "the hash of one part added to another"; in GGO, an open channel a bounded number of times,
then communication without it.

Differs: in the sources the adversary reads and modifies the same `t` wires, here it reads not all
and may modify any; in Shi the receiver publishes the hash key, here the sender; in the sources
the check is per wire, here it is on the assembled key; in GGO what follows is exclusion of
corrupted wires, here it is key growth. Linearity of the hash as a necessary condition is not
singled out in the sources: it arises from the model "any channel may be modified". A transfer
bound of the form `r₀/2^w₀` for the whole work in such a setting was not found.

**E2. A confirmation string.**

- De Lazzari, Stocco, Signorini et al., "Send the Key in Cleartext: Halving Key Consumption while
  Preserving Unconditional Security in QKD Authentication", arXiv 2603.25496, March 2026,
  [HTML](https://arxiv.org/html/2603.25496) [r: Section 3]. Alice sends a tag; Bob, if he
  accepted, returns the key itself in the open, otherwise a rejection; Alice continues only if
  her key came back. No new key is spent on the answer. A per-round, composable bound.
- Portmann, "Key recycling in authentication", IEEE TIT 2014 [r]: synchronization is possible if
  Bob sends an authenticated confirmation; the bit "accepted/rejected" leaks.
- Kiktenko et al. 2020 ([arXiv 1903.10237](https://arxiv.org/abs/1903.10237)): Bob's answer is
  authenticated with its own tag, which costs key [r].
- Patents on a receipt of delivery, US5509071A and US7916871 [u]: security is computational or an
  intermediary is needed.

Coincides: the confirmation is proved by knowledge of a secret that only the party that accepted
has; the answer is open and only on acceptance; no new shared key is spent on the answer.

Differs: in De Lazzari an already spent shared key is revealed, here it is a fresh string chosen
by Alice and delivered by splitting over the same channels; there is no multichannel model in the
source; a bound `1/2^c` on the whole session independent of the number of rounds was not found.

**E3. Using the key before its production is finished.**

- Ben-Or, Horodecki, Leung, Mayers, Oppenheim, TCC 2005 [u]: the key of an ε-secure QKD may be
  used in any way; for `n` runs the error is `nε`.
- Portmann 2014 [r]: the output suits any application; for `r` rounds the errors add up. The
  author does not treat an arbitrary adversary who adapts to the uses of the key.
- Portmann, Renner 2014/2022 [r]; Kiktenko et al. 2020 [r].

The general principle coincides: a key close to ideal may be used at once, and errors add up
linearly. Differs: an explicit theorem in which the adversary chooses the attack on the next round
after seeing data packets on pieces of earlier rounds while key growth is still running was not
found; it follows from the general frameworks. As a feature of a method it is probably not new.

**E4. Data in both directions and addressable pieces.**

- Toshiba, [US12689500B2](https://patents.google.com/patent/US12689500B2/en), priority
  2022-10-24, in force by label [r: claim 1 and the description via Google Patents]. A packet
  carries encrypted data and a key number, as well as the key number for the next data; the
  description mentions a one-time pad; the key is deleted after use at the transmitter and at the
  receiver. It has no authentication tag, no replay protection and no direction rule.
- ETSI GS QKD 014 (2019) [u]: the key identifier may be transmitted in the open.
- Handschuh, Preneel 2008; Bernstein 2005 [u]: with repeated verification under one mask the
  forgery probability grows with the number of attempts (compare `two_checks_double`).
- US6021203 (a pad is destroyed after use) [u]; Abel 2012,
  [arXiv 1212.5086](https://arxiv.org/abs/1212.5086) (offsets in the pad, dropping repeats) [u];
  Koolspan US7913085B2 (a key per packet with an offset) [u].

Coincides: the key number is open in the packet; one-time use and deletion of the key; a pad with
a Wegman-Carter tag; dropping repeats.

Not found: the direction of a piece fixed by its number alone; exactly one check per piece with
destruction whatever the outcome as a single protection against replay, reordering, a foreign
number and a packet brought before it was sent; a proved bound `r/2^v` on the whole work.

**E5. A threshold over channels without a finite field.**

- Ito, Saito, Nishizeki, Globecom 1987 [u]; journal version J. Cryptology 6(1), 1993 [u]. This is
  the same scheme: one random part for each maximal unauthorized set, every party outside that
  set receives the part.
- Cramer, Damgård, Ishai, TCC 2005; Benaloh, Leichter 1988 [u]; Kurihara et al. 2008,
  [ePrint 2008/409](https://eprint.iacr.org/2008/409) [u].
- Chan, Chou, Kim, arXiv [2509.25113](https://arxiv.org/html/2509.25113v1), 2025 [r]: the case
  (2,3) on XOR over routes, a passive adversary. SPREAD (INFOCOM 2005) [u].

The mechanism and the threshold property coincide completely. Application of exactly this scheme
to channels in the general form `(k, n)` was not found, but it is the substitution
"participant → channel".

**E6. Formal proofs.**

- Lochbihler, Sefidgar, "Constructive Cryptography in HOL", Isabelle AFP 2018,
  [document](https://www.isa-afp.org/browser_info/current/AFP/Constructive_Cryptography/document.pdf)
  [r: excerpts]. A secure channel from an insecure channel, a pad and a MAC; the MAC is a random
  oracle, one message. No universal hash, no reuse of the hash key, no repeats, no key growth.
- IBM report rz3514 [u]: by the search result, a proof checked in PVS of secure message
  transmission with ideal functionalities, not multiwire transmission.
- Queries for verified proofs for multiwire transmission, transmission with public discussion,
  an information-theoretic tag with a reused hash key, and key growth in Coq, Isabelle, EasyCrypt
  and Lean returned nothing.

### 8.3. Not verified

- The GGO PDF and the AFP document were read in fragments found by string search, not in full.
  ePrint 2009/519 returned 403 at that time.
- Without full text: Franklin-Wright 1998, Garay-Ostrovsky 2008, Ito-Saito-Nishizeki 1987,
  Kurihara 2008, Handschuh-Preneel 2008, Bernstein 2005, ETSI GS QKD 014.
- Patents: few Google Patents queries were made; the claim of US12689500B2 was read from the
  Google page and the status is taken from the label; the Japanese Toshiba family was not opened;
  official registers, CNIPA, J-PlatPat and paid databases were not used.
- The attribution of arXiv 1903.10237 (Kiktenko et al. 2020) was not rechecked.

## 9. Differences from the closest works regarding the device profile

Garay, Givens and Ostrovsky studied secure transmission over several lines with an open authentic
channel. They also showed how, in their model, to limit the number of uses of the public channel
to two when sending a sequence of messages. The idea of several lines, or of rare use of a public
channel, cannot be presented as discovered here.
[The authors' paper](https://web.cs.ucla.edu/~rafail/PUBLIC/113.pdf)

ETSI GS QKD 014 V1.1.1 describes obtaining a key by identifier at paired sites. In the profile
implemented here the identifier addresses a spendable mask and its descendants inside one
particular session. The profile has its own format; compatibility with the ETSI interface was not
checked.
[ETSI, Figure 2](https://www.etsi.org/deliver/etsi_gs/QKD/001_099/014/01.01.01_60/gs_QKD014v010101p.pdf)

Portmann studied reuse of the hash key in authentication and explicitly accounted for the fact
that the adversary may see acceptance or rejection. A comparison with the statements proved here
requires matching the exact set of observations and the conditions of composition.
[The author's publication](https://arxiv.org/abs/1202.1229)

**Commercial reference point: Quantum Bridge DSKE.** The vendor describes preloading of random data
between clients and a group of Security Hubs. Key establishment requests go through these nodes.
The authors also presented tests with network encryptors. A close commercial alternative
therefore exists to the promise of distributing symmetric keys with protection independent of
computational hardness.
[Vendor architecture](https://www.qubridge.io/dske) · [Authors' implementations and tests](https://arxiv.org/abs/2407.20969)

The profile implemented here has a different resource configuration. After preloading of the two
endpoint devices, each round needs only their own actions and three transmission paths. This
requires that in every round at least one path stays outside the adversary's observation.

## 10. Design features and the nearest known work

**This is not a legal opinion and not a statement of novelty.** The section compares features of
the device profile with the nearest known classes of solutions and says what establishes each
feature in this work. Searches for these features were limited to a few general queries; sources
marked **[u]** were seen only in search results and were not read.

### 10.1. Features

| No. | Feature | Technical effect | Established by | Nearest known |
| --- | --- | --- | --- | --- |
| F1 | The round tag is not sent in the open: it is split into shares by the same rules as the round value, and a tag share travels in the same frame as a value share | Everything the adversary reads before delivery on some routes depends neither on the round value nor on the tag; the authenticity bound and the secrecy bound are preserved for an adversary who uses what it read before delivery | `Veil.veil_exact`, `veil_bound`, `flight_view_secrecy`; `Conceal.veil_secrecy`; the profile `IC-PILOT-3`, +12 bytes per round | Secret splitting over routes with integrity control of the shares; authentication codes over a protected channel. See 10.2 |
| F2 | The sender's wait for an answer arises only if the send took place; a refusal to send leaves no trace; the first answer carrying the name of a waiting attempt ends the wait whatever its content | The device is checkable by three rules; a request under an absent mask does not affect a later attempt under the same name; one comparison per attempt | `Await.start_refused`, `await_sent`, `await_bound`; device tests | Protocols with retransmission and acknowledgment; numbered one-time authentication keys. Not searched separately |
| F3 | An answer brought to the sender before the receiver processed the attempt is accounted for in the bound by one term per answer | The numerical bound needs no assumption on the order of delivery of the answer | `Probe.hit_bound`, `Await.await_bound`, `Conceal.veil_secrecy_real` | Not found in what was examined |
| F4 | The session limits, the number of tag checks at the receiver and the number of answer comparisons at the sender, are set at preloading and coincide with the parameters of the bounds | The risk limit of a session is a number known before work begins; reaching a limit gives a refusal and replacement of the session | A rule of the reference bench with tests; the parameters `r`, `q` of the theorems | Limiting the number of uses of a key in Wegman-Carter schemes: well known |
| F5 | Secrecy of the content is proved for the whole observable exchange of one adaptive strategy, with an explicit bound on the contribution of rare events | The promise to a buyer is stated as a number for the given session limit | `Conceal.toeplitz_secrecy`, `toeplitz_secrecy_any` | Secrecy theorems for a one-time pad with authentication: known; machine verification for a protocol with repeats, restarts and reading in flight was not found in what was examined |
| F6 | The reference bytes are generated from the formal definitions; a second implementation was written from the specification without access to the reference; a device step over frames is provably equal to a step of the model | A manufacturer checks compatibility and sees which guarantee applies to which byte | Reference vectors generated from the Lean definitions; an independent second implementation; `Frames.receive_accepts` | The practice of verifiable specifications: known |
| F7 | The bound on distinguishing the content is proved for a game that, after rare stopping events, continues arbitrarily, in both directions, and is written in fractions without manual recomputation | The number in a contract applies to a mode that keeps working, not to a game cut off at a rare event; the normalization is checked by machine | `Carry.carry_secrecy`, `carry_fraction`, `pilot3_carry` | The technique "agreement up to a bad event" in game-based proofs: well known; machine verification for such a protocol was not found in what was examined |
| F8 | The device counts every presented set of round frames and every answer frame, not only the checks made; a session without status frames does not report the number of published records; a counter outside the store follows every spend | The session limits coincide with the indices of the bounds; no quantity depending on the record boundaries appears on the wire; the return of a copy of the store taken between two spends is rejected | Rules of the reference bench with tests | Key-use counters and monotonic counters against rollback: well known |

### 10.2. Sources for F1

- Schemes that split a secret into XOR shares over several routes with a two-dimensional integrity
  check that detects and locates modified shares **[u]** (`par.nsf.gov/servlets/purl/10568738`;
  `arxiv.org/abs/2509.25113`). Closest to "authenticity control over routes". Those results
  concern share-check codes, not a Wegman-Carter tag under a one-time mask that is split so that
  it cannot be read before delivery.
- Secret splitting with authentication codes in QKD networks with trusted repeaters **[u]**
  (`arxiv.org/abs/2602.00069`).
- Sending an authentication tag through a secure (wiretap) channel so that one key serves many
  messages **[u]** (`arxiv.org/abs/1708.02888`). The general idea "the tag is hidden from the
  adversary until it is checked" is there; the environment is different: a noisy channel, not
  several routes.
- US patent 10 015 011, "Apparatus and method for secure communication on a compound channel"
  **[u]**: secrecy under observation of one of two lines.
- US application 2008/0137868: shares of a random key by Shamir's scheme **[u]**.
- The classical literature on perfectly secure message transmission over several wires (Dolev,
  Dwork, Waarts, Yung, 1993, and later work) knows in general form the technique "a secret and its
  check information go in shares over the wires" **[u]**. F1 should therefore be regarded as
  probably known in general form; what can be discussed as a difference is the concrete
  construction (a tag under a one-time mask from a tree of masks, the same layout of shares, one
  check per attempt) together with a proved exact bound.

### 10.3. Sources for F1 read in detail

This comparison is of features, not a conclusion about novelty. Sources 1 and 2 were read in full
text; sources 3-6 by abstract and by the sections with the construction and the model, through
page text extraction (the primary PDFs did not open); source 7 did not open in the original, and
the information about it comes from two later works.

Features compared: k1, the secret goes in shares over several routes; k2, the check value is
itself split into shares over the same routes and cannot be read before delivery; k3, a
Wegman-Carter tag under a one-time mask, the masks taken from previously agreed values; k4, the
adversary reads shares in flight and then acts adaptively; k5, a numerical bound as a function of
the number of checks; k6, a bound on distinguishing the content over the whole session; k7,
machine-checked proofs.

| No. | Source | k1 | k2 | k3 | k4 | k5 | k6 | k7 | How read |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | Jha et al., "Enhancing NextG Wireless Security: A Lightweight Secret Sharing Scheme with Robust Integrity Check for Military Communications" (`par.nsf.gov/servlets/purl/10568738`; MILCOM 2024 by the reference in source 2) | yes | no | no | no | no | no | no | full text |
| 2 | Chan, Chou, Kim, "Two-Dimensional XOR-Based Secret Sharing for Layered Multipath Communication" (`arxiv.org/abs/2509.25113`, 2025-09-29) | yes | no | no | no | no | no | no | full text |
| 3 | Robertson, Schaffner, Verschoor, "Integrity from Algebraic Manipulation Detection in Trusted-Repeater QKD Networks" (`arxiv.org/abs/2602.00069`, 2026-01-20) | yes | yes | no | partly | no | no | no | abstract and sections |
| 4 | Chen et al., "Multi-message Authentication over Noisy Channel with Secure Channel Codes" (`arxiv.org/abs/1708.02888`, 2017) | no | no | partly | partly | yes, asymptotically | no | no | abstract and sections |
| 5 | US patent 10 015 011 B2, Boutros, Dedeoglu, Bloch, "Apparatus and method for secure communication on a compound channel" (priority 2014-02-24; lapsed for non-payment on 2022-07-03 by Google's register page) | partly | no | no | no | no | no | no | description and claims |
| 6 | US application 2008/0137868 A1, Sanders, Beals, "Distributed encryption methods and systems" (filed 2006-12-08; US patent 8 050 410 B2 was granted) | yes | no | no | partly | no | no | no | description and claims; the appendix with the verification is not shown |
| 7 | Dolev, Dwork, Waarts, Yung, "Perfectly Secure Message Transmission", J. ACM 40(1), 1993 | yes | not established | not established | yes | no | not established | no | the original was not read; from secondary sources |

What follows for F1.

- Source 3 is the closest. A secret is first encoded with an algebraic manipulation detection
  code, `(s, x, f(x, s))`, and only then split into additive shares over disjoint paths; the check
  data are thereby split over the same paths as the secret and are hidden as long as at least one
  path is clean. The adversary is computationally unbounded. So the general technique "the check
  value goes in shares together with the secret" was published before this work, and F1 in general
  form cannot be regarded as new.
- How the construction of this work differs from source 3, by what was read: the check there is a
  keyless code, not a Wegman-Carter tag under a one-time mask from a tree of masks; the bounds are
  given for one run (`forgery ≤ n·ℓ·ε + δ`), without dependence on the number of checks and
  without a bound per session; repeated runs and the leak through the bit "accepted/rejected" are
  named by the authors as open; the proofs are on paper. The environment is different: a QKD
  network with trusted nodes, a one-time pad on every hop.
- Sources 1 and 2 divide a message into XOR shares over three paths; integrity in source 1 is
  HMAC codes over the shares, and in source 2 there is none. This is computational integrity
  protection or none, without per-session bounds.
- Source 4 hides the tag from the adversary, but by a different means and in a different
  environment: one noisy channel and a code for a wiretap channel; the hash key is used many
  times.
- Sources 5 and 6 are splitting over channels without a split check value.
- Source 7 sets the problem "transmission over `n` channels with `t` captured" with zero error;
  what its protocols with check information do was not established from secondary sources.

Measurable quantities a buyer can compare. They are taken from what was read and from reports of
the reference bench; the comparison is not complete, since the environments and models differ.

| Quantity | `IC-PILOT-3` | Source 3 | Source 1 |
| --- | --- | --- | --- |
| Adversary | computationally unbounded; reads up to 2 routes of 3 in every attempt, interferes on all | unbounded; captures nodes as long as at least one clean path remains | interception and modification are claimed; formally, one share does not reveal the message; integrity is computational |
| What is needed in advance | a shared secret of 2 160 bytes per device and a source of secret randomness | QKD keys on every hop of every path | not stated |
| Overhead | 4.226 bytes on the wire and 3.128 bytes of secret randomness per byte of file | two field elements per secret; `n·ℓ` hop keys per secret | expansion by a factor of 1.5 |
| Bound per session | `(5r + q)/2^64 + r/2^8446` for authenticity, `(19r + 3q)/2^64` for distinguishing the content | none: one run | none |
| Repeats, restarts, early answer | in the model | outside the work | outside the work |
| Verification of the proofs | by machine, with an independent checker | on paper | simulation |

What remains unverified. Patent registers were not searched. Sources 3-6 were read through text
extraction, not in the primary PDF. The original of source 7 was not read. Works that cite source
3 or continue it were not searched for.

## 11. Further design features

**This is not a legal opinion and not a statement of novelty.** This section continues Section 10
for the features that follow. All sources in 11.2 were seen only in search results and not
read: **[u]**.

### 11.1. Features

| No. | Feature | Technical effect | Established by | Nearest known |
| --- | --- | --- | --- | --- |
| F9 | Accumulator: rounds over several routes are run in advance and without data, and their one-time keys are stored; a data block is later sealed by a stored key and goes over one channel, which the adversary may see and modify entirely | Separate routes are needed only during replenishment; the device does not begin a write for which there are not enough keys | The bounds `Carry.pilot3_carry` hold for any order of steps | Patents on a pad created in advance and distributed over several paths (11.2): in general form probably known |
| F10 | A reserve at provisioning: the same rounds between two stores before the devices part | The reserve keys are not distinguished from round keys by names or by accounting; the same theorems apply to them without a separate bound | A provisioning option of the reference bench; the theorems of F9 apply | Not searched separately |
| F11 | A key for a third-party encryptor is cut from a whole one-time data key; the receiver cuts its copy only on a grant: a block sealed by one more one-time key that names the keys cut | An identifier modified in flight cannot make the receiver hand the encryptor material that the sender still considers whole; forgery of the grant is included in the data-forgery bound | `Supply.pilot3_spare`, `Agree.pilot3_agree`, `Ticket.toeplitz_bad`, `Rollover.spare_tilt` | Checking that the second side holds a key, and authenticity of key identifiers, in QKD key management systems (11.2): known in general form |
| F12 | The secret of the next session is cut from the pad parts of whole unused keys of the current one; the sending device names the keys by its own ledger (the smallest names); the ticket is a control block under one more one-time key; the device seals such blocks only at a rollover | A new session needs no manual preloading; the receiver takes the keys only on a ticket whose forgery is included in the bound | `Rule.device_names`, `Ticket.toeplitz_ticket`, `Rollover.pilot3_rollover` | Refreshing the authentication key from a part of the new key in QKD and reuse of the Wegman-Carter key (11.2): known in general form; the difference is selection by the device ledger, whole keys, and a proved bound for two sessions together |
| F13 | The bytes of the pad parts of the named keys are divided into three parts with no common bytes: the secret, the receipt key, and the one-time masks of the receipt; the receipt is the tags of a universal hash of the entire new secret under that key, added to the masks; the sender opens the new session only on it, while its old session is closed after the ticket, and an undelivered ticket is sealed once more under the next key | The sender does not begin a new session before the receiver has finished the old one, except for an event of the stated probability; the receipt visible to the adversary does not depend on the new secret; if both sides hold the same uniform receipt hash key and the same receipt masks, and the difference between their new secrets is fixed independently of that key, an honestly computed receipt passes despite the difference with probability at most 2^(-8t) over the hash key, where t is the tag length in bytes (pilot/SPEC.md, section 13.1); the model uses a single new secret for both sides | `Rollover.cut_uniformR`, `rollLeaf`, `roll_step`, `pilot3_rollover`; Lean reference vectors for the receipt | Checking that keys agree by a universal hash after agreement in QKD (11.2): known; the difference is that the mask and the check key are taken from unused bits of the same keys, and the bound is included in the theorem on two sessions |
| F14 | The bounds add up for a chain of any number of sessions: `19r + 3q` for the last and `60r + 10q + 1` for each rolling session | The risk limit of the whole life of a pair of devices is a sum known in advance from the session limits | `Rollover.sessions_tilt` | Not found in what was examined |

### 11.2. What search results showed

- US patents 10 356 054 and 11 595 359, "Method for establishing a secure private
  interconnection over a multipath network" **[u]**: by the description in the search results, a
  one-time pad is created in advance and distributed over several paths, and the data sealed by it
  may go over one channel. Closest to F9. What it says about authenticity, about an adversary who
  modifies frames, and about session limits needs to be read.
- US patent 12 701 108, "One time pad key exchange" **[u]**: a key buffer that is continuously
  replenished and consumed as needed.
- Canadian patent 2 466 704 and US application 2003/0149869 **[u]**: gamma and ciphertext over two
  separately laid paths.
- C. Portmann, "Key recycling in authentication" (arXiv:1202.1229) **[u]**: reuse of the hash key
  in a Wegman-Carter scheme and the leak through the answer "accepted/rejected". Relevant to F12
  and to the forgery bound.
- Preprint arXiv:2603.02375 (2026) **[u]**: a part of the new key is set aside for refreshing the
  authentication key of the next session. Relevant to F12.
- Checking that keys agree by a universal hash after error correction in QKD (arXiv:1705.06664)
  **[u]**. Relevant to F13.
- QKD key management: checking that the second side holds a key before use (the Q3P protocol,
  arXiv:1801.01710), exchange of key identifiers under the current authentication key (US patent
  11 728 980), attacks on dependent keys when identifiers are mishandled (arXiv:2509.12478)
  **[u]**. Relevant to F11: authenticity of identifiers is known in general form.
- ETSI GS QKD 014: by the search results, a key request by identifier is protected by the
  transport (HTTPS), and the interface has no separate check of the identifier by a one-time code
  **[u]**.

### 11.3. What was not done

The sources of 11.2 were not read. A patent database search for features F9-F14 was not
carried out.


