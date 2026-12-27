# Security policy

## Reporting a vulnerability

Report it privately through GitHub:
[open a private report](https://github.com/vpetreski/proofloop/security/advisories/new). Please do not open a public
issue for it. The best report is a `Solution.antt`, the challenge it answers and the rattle commit you built.

## What counts

proofloop makes one promise: nothing is called proved or refuted unless AnTT accepted it against the frozen spec. These
break it:

- a `Solution.antt` that passes the gate without a proof the kernel accepted, for example with an axiom, a hole, or a
  contract other than the spec's;
- a committed claim that `proofloop verify` passes although the proof beside it does not support it;
- a model answer that writes a file, runs a command or changes the spec, the harness or the project file while
  `proofloop run` handles it.

## What belongs elsewhere

- A false statement that AnTT itself accepts is a fault in [Rattle](https://github.com/anthropics/rattle). Its
  [soundness record](https://github.com/anthropics/rattle/blob/main/antt/docs/soundness-record.md) lists the known ones.
  Tell proofloop too if the gate could refuse the text that triggers it.
- A spec that says less than it should is not a vulnerability; an ordinary issue is the right place for it.

There are no releases: fixes go to `main`. AnTT is a research preview and has not been audited, so read
[what you trust](README.md#what-you-trust) before relying on a result.
