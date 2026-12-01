Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 94). *)
Lemma NUM74X279 : 1536118024 = 1536118026 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
