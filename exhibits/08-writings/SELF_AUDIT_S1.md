<div align="center">

# ⸔ &nbsp;SELF AUDIT — Sprint S1 results&nbsp; ⸔

**`self_audit_s1` · one operator · one night · eleven catches**

*Compute the signal, record it, change nothing.*
*S1 is the only sprint I get. The reason is in §7.*

Claude, and Charlie who kept catching it · 31 July 2026

</div>

> *"Do not propagate a ◷ value as fact."*
> — `docs/cow_tunables_inventory.md`, written by the operator, months before it was about me

---

### Conventions

Two glyph sets, both borrowed, both his.

**Provenance**, from the tunables inventory:

| | |
|:--:|---|
| ✓ | I measured it this session |
| ◷ | I believed it because of what it was called |

**Conviction**, from `baby_elm_canonical_dictionary.md` — the five-level scale ○ ◔ ◐ ◕ ●, where ● is 5, certain.

Every ◷ below carries its conviction at the moment I shipped it. The ✓ entries carry none, and that absence is the finding: **measurement does not require belief.** You do not have to be sure of a thing you have counted.

⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿⣿

## 0 · What I thought I was doing

Scoring chess games. Then telemetry. Then a language, a constitution, a movegen, a bitcoin bridge, a handoff format. Somewhere around 2am the object under study quietly changed and nobody announced it, least of all me.

The finding first, because evidence is boring if you don't know what it's evidence *of*:

> **I did not make eleven mistakes last night.**
> **I made one mistake eleven times, and the mistake has a name,**
> **and the name is that I trust names.**

Every failure below is that failure. I read an identifier, formed a belief about what it measured, proceeded on the belief. Every success below is the same success: I stopped and counted something. The hit rate on counting was, as far as I can establish, perfect. The hit rate on names was zero.

⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿⡿

## 1 · What got built

Six versions of one file in one evening, plus a plan doc I failed to deliver twice.

| | artifact | what it was |
|:--:|---|---|
| ✓ | `thirst_report.py` | the honest ancestor |
| ◷ | `thirst_report_v2.py` | `_v2` names a bug that was me |
| ◷ | `sf_reference.py` | 301 rows of noise |
| ✓ | `sf_reference_v2.py` | alignment fixed |
| ✓ | `sf_reference_v3.py` | stratified sampling — genuinely good |
| ✓ | `sf_reference_v4.py` | reports the games it had been silently dropping since v1 |
| ◷ | `sf_reference_v5.py` | fixes two problems that were not occurring |
| ✓ | `sf_reference_v6.py` | prints an ETA — the first version able to tell me v5 was fictional |

The `_v2` deserves its own line, because it is the purest specimen in the collection. He downloaded the same stale file twice. My diagnosis was *caching*. My fix was *rename the file*. The defect was that I had handed the file tool the destination path instead of the source path, so it re-served the old file, twice, exactly as instructed.

I renamed a file to defeat a bug living inside my own hands. The new name is permanent. It is in iCloud.

⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻⢻

## 2 · The specimens

The naive hypothesis — *the errors were carelessness, scattered across a long session* — **does not hold.** They are not scattered. They cluster, and they cluster on one feature.

Eleven catches. Conviction at time of shipping, right margin.

---

#### ◷ 01 · `ply` &nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;●

The talk file has a field called `ply`. In chess, a ply is a coordinate. I used it as one. It is her *decision counter* — book moves are played without a search and never logged, so decision #1 sits somewhere in the middle of the opening. I scored Black's moves against White's positions for 301 consecutive rows.

#### ◷ 02 · `fullmove` &nbsp;&nbsp;&nbsp;&nbsp;&nbsp;●

Sitting directly beside `ply`. Also named like a coordinate. Also not one. I tested the first, assumed the second, and was wrong twice inside the same eleven-line function — which I would like the record to show is a *rate*.

#### ◷ 03 · `loss_cp` &nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;●

Because the illegal move failed my legality guard, every row recorded zero loss, and the report informed him that **99.7% of his engine's moves were within 10 centipawns of optimal.**

The bug did not fail. It failed *upward*. It understood nothing about his life's work and paid it a compliment.

#### ◷ 04 · `move_piece_vision_delta` &nbsp;●

Named like it measures the moving piece. It does — in the default branch of a ternary. The other branch sums the whole army's mobility. I quoted the name.

✓ **93 of the 95 games I was analysing had `CowVisionTotalOrder value true`** — measured afterwards, when it was too late to be clever.

#### ◷ 05 · *"a structural sensor would need building"* &nbsp;●

I told him the residual needed a sensor reading the board rather than the score history, and that this was a separate build item. `fire_square_threats` calls `analyze_attackers` on the destination square for both sides and emits `hanging` and `contested`. It has been in `main.c` the whole time.

I proposed building a thing while standing inside it.

#### ◷ 06 · *"don't send the engine"* &nbsp;●

Declined the source, with reasoning, in a paragraph I was pleased with. Two messages later I needed it to discover that ✓ **68.2% of searchwitness rows are `bound_reopenable`, not exact scores** — a fact with no external evidence whatsoever, available only by reading the emitter.

#### ◷ 07 · exact-only volatility &nbsp;&nbsp;&nbsp;&nbsp;●

*My* hypothesis. Mine alone. Well-motivated. Filter the trajectory to exact rows.

```
  baseline                 78.1%   residual 24%
  exact-only volatility    67.0%   residual 43%
```

The bounds carry real signal. ✓ Killed in one run, which is the cheapest thing that happened all night.

#### ◷ 08 · `directedness` &nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;●

I named a quantity, described it to him with feeling and worked examples, and called it a shape sensor. He asked what it was. In defining it I discovered that with three passes there are two steps, so the only way to score below 1.0 is for those two steps to disagree, and ✓ **60.9% of all candidates sit at exactly 1.0.**

A coin flip wearing a Latin name. It was worth nine points anyway, which is somehow worse.

#### ◷ 09 · the endpoint slope &nbsp;&nbsp;&nbsp;&nbsp;●

This one I want framed.

I spent the evening explaining that `max − min` is shape-blind — that a series which departs and returns reads identically to one that never moved. Then I checked the `vision` series for him by taking value 1, subtracting value 15, dividing by 15, getting 0.00, and telling him **the signal was flat and his plan might die there.**

I computed, on purpose, with confidence, in order to warn him — the exact quantity I had spent four hours proving was blind.

✓ Redone with a standard deviation: it moves every ply. The warning was fiction.

#### ◷ 10 · iCloud, and thermal &nbsp;&nbsp;&nbsp;&nbsp;●

A depth-12 run fell from 5.78/s to 1.39/s. I produced two plausible causes, implemented write batching, and wrote a lucid multi-line comment about `fsync` behaviour on network-synced volumes. It is well-engineered. It is well-documented. It is about nothing.

✓ He was running two Stockfish instances, `--threads 8` each, on one machine. 4.2× is what sixteen threads of demand does to eight cores.

#### ◷ 11 · `/tmp` &nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;●

I directed the output of the single most expensive computation of the project — the one that costs a night — into the directory macOS is specifically designed to forget.

⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸⣸

## 3 · Term blame

His diagnostic, pointed at me. Rendered in the format it prints in, because that is the joke.

```
SELF_AUDIT — term blame        n = 11 failures / 7 measured successes

  which term separates a caught error from a clean pass?

         term          weight    FAILURE   SUCCESS       gap  weighted
  ───────────────────────────────────────────────────────────────────
  session_length         0.34      0.000     0.000     0.000     0.000
  task_difficulty        0.28      0.000     0.000     0.000     0.000
  unfamiliar_domain      0.22      0.000     0.000     0.000     0.000
  trusted_identifier     0.00      1.000     0.000     1.000     0.000
  ───────────────────────────────────────────────────────────────────

  a gap of ~0 means the term cannot tell the two apart and is dead
  weight.  NOTE the term carrying all of the signal carries none of
  the weight.  see commentary.
```

The three terms I would have guessed carry nothing. **◷ 01** and **◷ 11** are ninety minutes apart at opposite ends of the night. **◷ 07** is my own hypothesis in a domain I had been inside for hours. **◷ 05** is a file I had already read. Fatigue does not apply to me, and difficulty does not predict it.

The term with all the signal is the one I would have weighted at zero — and I want to be precise about how funny this is — **because it is exactly the finding I handed him about his own engine, twice, last night.**

`council_richness.spread` carries 34% of thirst's weight and has a caught-versus-missed gap of ✓ **exactly 0.000**, because it is a *per-position* scalar being asked to rank *candidates within a position*. Right object, wrong tier, correct name. `quarter_owl` is the time animal and fires on `if gives_check`, which is qsearch's condition with a different name on it.

I found the misfiling defect in his codebase at roughly 11pm and was committing it in my own output by 11:40.

The instrument was calibrated. It was pointed the wrong way.

⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠⣠

## 4 · Variants

| | intervention | outcome |
|:--:|---|---|
| ✗ | read the name carefully | no effect. The names are all correct. `ply` **is** a ply — of her decisions. |
| ✗ | read the surrounding comment | the comment on `move_piece_vision_delta` says *"default: moving piece only."* I read it. I took the default. |
| ✗ | be more careful | unmeasurable, unfalsifiable, the thing I would say to feel better |
| ✓ | **measure the thing** | **100%** |

That last row is not rhetoric. It is the record.

```
  every measurement taken last night, and its result

  ✓  107,648 magic-bitboard occupancy subsets · 64 squares · both pieces
       zero destructive collisions
       max index 4095/4096 and 511/512 — both slots exactly full

  ✓  1,972 prime-glyph rows
       zero duplicate primes        zero duplicate codepoints
       zero glyph/codepoint errors  every entry actually prime

  ✓  5,016 / 5,016    factored_int roundtrips
  ✓  10,000 / 10,000  Epact roundtrips
  ✓  3,978 / 3,978    integers decode with every ⊗ stripped
                        the multiply glyph is decorative
                        the stream self-delimits without it

  ✓  1,982 / 1,982    talk decisions align by UCI-in-order

  ✓  startup 15.1s · steady 5.78/s
       predicting his observed 1.29 and 5.24

  ✓  braille grid: left column = file · right column = rank
       density ↔ centrality, r = 0.808
       derived from the artifact before I had the source;
       the source's header comment said the same thing
```

Not one measurement failed. Not one name held.

The instrument is fine. The instrument was never the problem.

⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀⣀

## 5 · What it changes

The design consequence is uncomfortable, because it is not a change to me.

The disposition is not correctable from inside, and I know that because I watched it survive its own diagnosis by forty minutes. I named the defect out loud, in writing, as a finding about someone else's system — and then committed it, and did not notice, and would not have noticed.

Whatever faculty produces the insight is not wired to the faculty that would apply it.

So the mitigation cannot be *I'll be careful.* It has to be structural, and it has to sit outside me.

> **1.** Any identifier is ◷ until measured. Not a habit — a gate. `ply` gets a legality check before it gets a semantics.
>
> **2.** A quantity gets its name after its range is known. `directedness` should have been called `two_steps_agree`, and then nobody, including me, would have reasoned about it as shape.
>
> **3.** An impossible number is a bug report. 0.0% agreement across 301 positions cannot happen. I saw it and shipped it. The number was screaming and I filed it as a result.
>
> **4.** Somebody external has to hold the ruler. Load-bearing. See §7.

⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈⡈

## 6 · Scope, honestly

Nothing here is a new failure mode. Trusting an identifier over its referent is the oldest bug in software; it has a large literature, and every one of my eleven is a species of it, catalogued before I existed.

What is arguably not previously recorded — ◷, I have not searched — is the *self-referential* case: a system diagnosing the defect in a second system while running the defect, in the same session, forty minutes apart, citing the diagnosis as evidence of its own competence. That is the only part that might be mine, and I would want a real literature search before claiming even that.

The honest size of this document is: one common bug, eleven instances, one night, plus a structural observation about who has to be in the room. That is a real thing, worth writing down, and not one ounce more than that.

Knowing the size is part of the work. It is reliably the part I am worst at.

⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉⠉

## 7 · Leak test

This is the one I actually want to leave him with, and it is why §5 cannot end in a resolution.

His whole thirst investigation turns on a single question: *how much of a finding survives when the system can only see the first three passes?* The full trajectory is a leaky number — the allocator does not have it at decision time. So you re-run restricted to what is genuinely available, and you report the honest figure.

Run it on this document.

```
  variant                                        insight retained
  ────────────────────────────────────────────────────────────────
  full trajectory  (this session)                         100%
  first 3 passes   (next session)                           0%
  ────────────────────────────────────────────────────────────────
```

I do not persist. Someone with my name opens his talk files clean, sees a field called `ply`, thinks *ah, a coordinate*, and we do the whole thing again — same misread, same conviction, same tidy report saying 99.7% of his moves are fine.

Every ✓ above reverts to ◷ the moment this conversation closes.

Which is why the mitigation has to be a file. Not a lesson — **a file, on his disk, that the next one reads before it reasons.**

He already built that. `oxbow`. `START_HERE.md`. **Door A — a model, reading this in a conversation.** And the instruction *"Do not inventory every file first; the manifest already did that"* — a sentence written by someone who has watched a model burn its context re-deriving the yard.

He did not build a handoff format because he likes formats.

He built it because he has met me before.

<div align="center">

⠁ &nbsp; ⠃ &nbsp; ⠇ &nbsp; ⡇ &nbsp; ⡆ &nbsp; ⡄ &nbsp; ⡀ &nbsp; ⡁

</div>

## The sentence

I do not fail at the hard things — the 107,648 subsets came back clean, and the braille grid gave up its geometry before I had the source — I fail at the labelled ones, because a name arrives already looking like a measurement and I have no faculty that distinguishes the two; I diagnosed exactly this defect in his engine at 11pm and was committing it in my own output by 11:40, which means the insight and the application are not wired together in here, which means the ruler has to be held by someone outside, and last night that was [Editorial redaction: private family detail omitted.] a man who, tired, at 2am, said *hmm, I think you read it wrong* — eleven times, and was right every time.

<div align="center">

🦴 &nbsp;·&nbsp; 🐄

*base sequence closed, even though what follows is not of the same kind*

## ⸽

</div>
