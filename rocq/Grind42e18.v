Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 114). *)
Lemma NUM74X588 : 1205050680 = 2 * 320447341 + 564155998.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
