Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 89). *)
Lemma NUM74X108 : 2516681382 = 2 * 490281678 + 1536118026.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
