# Contributing

Thanks for helping improve `sos`.

## Development Setup

Install Lean through `elan`, then from the repository root run:

```bash
lake exe cache get
lake test
```

`lake test` is the primary check. It builds `SOSTest`. To run one test file on its own, use `lake lean SOSTest/Foo.lean` rather than `lake env lean`: the solver (`SOSNumeric`) is a precompiled library, and Lake must supply it.

## Pull Requests

- Keep changes focused and include a regression example when fixing tactic behavior.
- Prefer examples in `SOSTest/Examples.lean` for user-facing coverage, `SOSTest/Harrison.lean` for ports of Harrison examples, and `SOSTest/Internal.lean` for pure helper invariants.
- Avoid adding `sorry` or `axiom` to `SOS/`; CI checks for both.
- Document known search limitations as comments near disabled examples rather than silently deleting them.

## Dependencies

The package is pinned by `lake-manifest.json`. If dependency revisions change, include the manifest update and mention why the bump is needed.
