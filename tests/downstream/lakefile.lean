import Lake
open Lake DSL

package sosDownstream where
  /- Model a cache-producing consumer such as Mathlib. The proof oleans are
  portable; the precompiled solver library (`SOSNumeric`) is built locally. -/
  platformIndependent := true

require sos from "../.."

lean_lib SosConsumerPlain

@[test_driver]
lean_lib SosConsumerTest

lean_exe sosConsumer where
  root := `Main
